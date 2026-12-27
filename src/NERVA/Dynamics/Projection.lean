module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Separating additive responses from joint effects

A row can be a history and a column a stimulus. Entries are real-valued
observations of one output. All cells of the rectangle have equal weight,
including repeated stimulus values. The decomposition concerns squared
error on the full table. It makes no prediction about language loss on
the natural diagonal.
-/

@[expose] public section

namespace NERVA.Dynamics.Projection

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def average (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I

theorem sum_average [Nonempty I] (f : I → ℝ) :
    (∑ _ : I, average f) = ∑ i, f i := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

variable (z : I → J → ℝ)

def row (i : I) := average (z i)
def col (j : J) := average fun i => z i j
def grand := average (row z)

theorem grand_eq : grand z = average (col z) := by
  unfold grand row col average
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
  ring

def additive (i : I) (j : J) := row z i + col z j - grand z
def residual (i : I) (j : J) := z i j - additive z i j

theorem row_zero [Nonempty J] (i : I) : ∑ j, residual z i j = 0 := by
  simp only [residual, additive, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [grand_eq, sum_average, show (∑ _ : J, row z i) = ∑ j, z i j from sum_average (z i)]
  ring

theorem col_zero [Nonempty I] (j : J) : ∑ i, residual z i j = 0 := by
  simp only [residual, additive, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show (∑ _ : I, grand z) = ∑ i, row z i from sum_average (row z),
    show (∑ _ : I, col z j) = ∑ i, z i j from sum_average (fun i => z i j)]
  ring

variable [Nonempty I] [Nonempty J]

/-- Every sum of a row and a column function is orthogonal to the
interaction. In particular the interaction cannot change either margin. -/
theorem orthogonal (r : I → ℝ) (c : J → ℝ) :
    ∑ i, ∑ j, residual z i j * (r i + c j) = 0 := by
  simp only [mul_add, Finset.sum_add_distrib]
  have hr : ∑ i, ∑ j, residual z i j * r i = 0 := by
    simp only [← Finset.sum_mul, row_zero, zero_mul, Finset.sum_const_zero]
  rw [hr, zero_add, Finset.sum_comm]
  simp only [← Finset.sum_mul, col_zero, zero_mul, Finset.sum_const_zero]

omit [Nonempty I] [Nonempty J] in
def energy (v : I → J → ℝ) := ∑ i, ∑ j, (v i j) ^ 2

/-- The extra cost of any additive approximation is exactly its squared
distance from the projection. No symmetry of the two axes is required. -/
theorem decompose (r : I → ℝ) (c : J → ℝ) :
    energy (fun i j => z i j - (r i + c j)) =
      energy (residual z) + energy (fun i j => additive z i j - (r i + c j)) := by
  have h := orthogonal z (fun i => 2 * (row z i - r i))
    (fun j => 2 * (col z j - grand z - c j))
  unfold energy
  rw [← add_zero (∑ i, ∑ j, (residual z i j)^2 + ∑ i, ∑ j, (additive z i j - (r i + c j))^2)]
  conv_rhs => rhs; rw [← h]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold residual additive
  ring

theorem best (r : I → ℝ) (c : J → ℝ) :
    energy (residual z) ≤ energy (fun i j => z i j - (r i + c j)) := by
  rw [decompose]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The fitted entries, unlike the individual row and column offsets,
are unique even when the response has nonzero interaction. -/
theorem equal_error_iff (r : I → ℝ) (c : J → ℝ) :
    energy (fun i j => z i j - (r i + c j)) = energy (residual z) ↔
      ∀ i j, additive z i j = r i + c j := by
  rw [decompose, add_eq_left]
  unfold energy
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), sq_eq_zero_iff, sub_eq_zero]

/-- The residual vanishes exactly for additive tables. -/
theorem exact_iff :
    energy (residual z) = 0 ↔
      ∃ (r : I → ℝ) (c : J → ℝ), ∀ i j, z i j = r i + c j := by
  constructor
  · intro h
    refine ⟨row z, fun j => col z j - grand z, ?_⟩
    unfold energy at h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    intro i j
    have hi := h i (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hi
    have he := hi j (Finset.mem_univ _)
    rw [sq_eq_zero_iff, residual, sub_eq_zero, additive] at he
    exact he.trans (add_sub_assoc _ _ _)
  · rintro ⟨r, c, h⟩
    have hb := best z r c
    simp only [energy, h, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero] at hb
    exact le_antisymm hb (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The empirical energy split about the grand mean. -/
theorem variance :
    energy (fun i j => z i j - grand z) =
      energy (residual z) + energy (fun i j => additive z i j - grand z) := by
  simpa only [add_zero] using decompose z (fun _ => grand z) (fun _ => 0)

end

end NERVA.Dynamics.Projection
