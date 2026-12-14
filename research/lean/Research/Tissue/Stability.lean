import Mathlib

/-! A linear absolute-activity envelope for a finite tissue. A row is
indexed by its receiving cell. The envelope permits signed coefficients
and changing connectivity. It is a statement about one defined update
map; applying it to a spiking circuit requires a separate domination bound. -/
namespace Research.Tissue
open Finset
open scoped BigOperators

variable {Cell : Type*} [Fintype Cell]

abbrev Field (Cell : Type*) := Cell → ℝ
abbrev Coupling (Cell : Type*) := Cell → Cell → ℝ

def ActivityBound (x : Field Cell) (bound : ℝ) : Prop := ∀ i, |x i| ≤ bound

def RowBound (w : Coupling Cell) (q : ℝ) : Prop := ∀ i, ∑ j, |w i j| ≤ q

noncomputable def response (w : Coupling Cell) (x : Field Cell) : Field Cell :=
  fun i => ∑ j, w i j * x j

theorem response_bound {w : Coupling Cell} {x : Field Cell} {q bound : ℝ}
    (hBound : 0 ≤ bound) (hRows : RowBound w q) (hState : ActivityBound x bound) :
    ActivityBound (response w x) (q * bound) := by
  intro i
  calc
    |response w x i| ≤ ∑ j, |w i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |w i j| * bound := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hState j) (abs_nonneg _)
    _ = (∑ j, |w i j|) * bound := by rw [Finset.sum_mul]
    _ ≤ q * bound := mul_le_mul_of_nonneg_right (hRows i) hBound

/-- The absolute row bound is exact for uniform one-step guarantees.
Each target can attain its row sum when its incoming signs align. -/
theorem row_bound_iff_unit_response {w : Coupling Cell} {q : ℝ} :
    RowBound w q ↔ ∀ x, ActivityBound x 1 → ActivityBound (response w x) q := by
  classical
  constructor
  · intro rows x hx
    simpa using response_bound zero_le_one rows hx
  · intro bounded i
    let input : Field Cell := fun j => if w i j < 0 then -1 else 1
    have hInput : ActivityBound input 1 := by
      intro j
      dsimp [input]
      split <;> simp
    have hExact : response w input i = ∑ j, |w i j| := by
      unfold response
      apply Finset.sum_congr rfl
      intro j _
      dsimp [input]
      split
      · rename_i negative
        simp [abs_of_neg negative]
      · rename_i nonnegative
        simp [abs_of_nonneg (le_of_not_gt nonnegative)]
    have hBound := bounded input hInput i
    rw [hExact, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hBound
    exact hBound

noncomputable def unforced (w : ℕ → Coupling Cell) (initial : Field Cell) : ℕ → Field Cell
  | 0 => initial
  | n + 1 => response (w n) (unforced w initial n)

theorem switched_decay {w : ℕ → Coupling Cell} {initial : Field Cell} {q bound : ℝ}
    (hQ : 0 ≤ q) (hBound : 0 ≤ bound) (hRows : ∀ n, RowBound (w n) q)
    (hInitial : ActivityBound initial bound) (n : ℕ) :
    ActivityBound (unforced w initial n) (q ^ n * bound) := by
  induction n with
  | zero => simpa [unforced] using hInitial
  | succ n ih =>
    have h := response_bound (mul_nonneg (pow_nonneg hQ n) hBound) (hRows n) ih
    have hScale : q * (q ^ n * bound) = q ^ (n + 1) * bound := by rw [pow_succ]; ring
    simpa only [unforced, ← hScale] using h

/-- A degree bound and a per-contact bound give a size-independent row
bound when their product is bounded. -/
theorem row_bound_of_degree {N : ℕ} {perEdge : ℝ} (hEdge : 0 ≤ perEdge)
    {w : Coupling Cell} [DecidableEq Cell]
    (degree : ∀ i, (Finset.univ.filter fun j => w i j ≠ 0).card ≤ N)
    (strength : ∀ i j, |w i j| ≤ perEdge) : RowBound w (N * perEdge) := by
  classical
  intro i
  let support := Finset.univ.filter fun j => w i j ≠ 0
  have hSum : (∑ j ∈ support, |w i j|) = ∑ j, |w i j| := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hAbsent
    have hZero : w i j = 0 := by simpa [support] using hAbsent
    simp [hZero]
  rw [← hSum]
  calc
    (∑ j ∈ support, |w i j|) ≤ ∑ _j ∈ support, perEdge :=
      Finset.sum_le_sum (fun j _ => strength i j)
    _ = support.card * perEdge := by simp
    _ ≤ N * perEdge := mul_le_mul_of_nonneg_right (by exact_mod_cast degree i) hEdge

/-- For a homogeneous two-step loop, arbitrary attenuation from a
positive initial trace is possible exactly below unit loop gain. -/
theorem loop_quiet_iff {product initial : ℝ} (_hProduct : 0 ≤ product)
    (hInitial : 0 < initial) :
    (∀ ε > 0, ∃ n : ℕ, product ^ n * initial < ε) ↔ product < 1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h initial hInitial
    by_contra hnlt
    have hPow : 1 ≤ product ^ n := one_le_pow₀ (le_of_not_gt hnlt)
    have hTrace := mul_le_mul_of_nonneg_right hPow hInitial.le
    linarith
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hInitial) h
    exact ⟨n, (lt_div_iff₀ hInitial).mp hn⟩

end Research.Tissue
