import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! H114. Exact integer counts before applying any per-cell gain. Translation
on Fin 64 wraps at the image boundary. Offsets start at the anchor.
Changing the anchor convention by a common translation is harmless for a
complete table, but must be reflected in the actual anchor assignment. -/
namespace Research.TerminalPooling

abbrev Pixel := Fin 64 × Fin 64
abbrev Offset := Fin 4 × Fin 4
abbrev Plane := Fin 3

def index (i : Fin 4) : Fin 64 := ⟨i.val, by omega⟩
def shift (d : Offset) : Pixel := (index d.1, index d.2)

theorem sizes : Fintype.card Pixel = 4096 ∧ Fintype.card Offset = 16 ∧
    Fintype.card (Plane × Offset) = 48 := by simp [Pixel, Offset, Plane]

theorem distinct (x : Pixel) : Function.Injective (fun d => x + shift d) := by
  intro i j h
  have eq : shift i = shift j := add_left_cancel h
  exact Prod.ext (Fin.ext (congrArg (fun p : Pixel => p.1.val) eq))
    (Fin.ext (congrArg (fun p : Pixel => p.2.val) eq))

def direct (f : Pixel → ℕ) (x : Pixel) := ∑ d : Offset, f (x + shift d)
def horizontal (f : Pixel → ℕ) (x : Pixel) := ∑ i : Fin 4, f (x.1 + index i, x.2)
def pooled (f : Pixel → ℕ) (x : Pixel) := ∑ j : Fin 4, horizontal f (x.1, x.2 + index j)

theorem exact_pool (f : Pixel → ℕ) (x : Pixel) : pooled f x = direct f x := by
  rw [direct, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- A common gain per receiver may be applied once to the pooled count.
This uses exact distributive arithmetic, without a floating-point claim. -/
theorem reuse {R : Type} [Semiring R] (gain : R) (f : Pixel → ℕ) (x : Pixel) :
    gain * (pooled f x : R) = ∑ d : Offset, gain * (f (x + shift d) : R) := by
  simp only [exact_pool, direct, Nat.cast_sum, Finset.mul_sum]

theorem per_plane (f : Pixel → ℕ) (h : ∀ p, f p ≤ 10) (x : Pixel) : pooled f x ≤ 160 := by
  rw [exact_pool]
  calc
    direct f x ≤ ∑ _ : Offset, 10 := Finset.sum_le_sum fun _ _ => h _
    _ = 160 := by simp [Offset]

theorem per_cell (f : Plane → Pixel → ℕ) (h : ∀ b p, f b p ≤ 10) (x : Pixel) :
    (∑ b, pooled (f b) x) ≤ 480 := by
  calc
    _ ≤ ∑ _ : Plane, 160 := Finset.sum_le_sum fun b _ => per_plane (f b) (h b) x
    _ = 480 := by simp [Plane]

/-- Number of deliveries of one spike, for arbitrary anchor usage. -/
def coverage (uses : Pixel → ℕ) (p : Pixel) := ∑ d : Offset, uses (p - shift d)

theorem weighted (uses f : Pixel → ℕ) :
    (∑ x, uses x * pooled f x) = ∑ p, coverage uses p * f p := by
  simp only [exact_pool, direct, coverage, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun p d => uses (p - shift d) * f p)]
  refine Finset.sum_congr rfl fun d _ => Fintype.sum_equiv (Equiv.addRight (shift d)) _ _ ?_
  intro x
  simp

/-- Each source belongs to exactly 16 entries of a complete table. -/
theorem all_anchors (f : Pixel → ℕ) : (∑ x, pooled f x) = 16 * ∑ p, f p := by
  simpa [coverage, Offset, Finset.mul_sum] using weighted (fun _ => 1) f

theorem one_pixel (p : Pixel) :
    (∑ x, pooled (fun q => if q = p then 1 else 0) x) = 16 := by
  simp [all_anchors]

/-- A common factor works on all images exactly when coverage is constant.
Uneven usage alone does not establish a bias. -/
theorem uniform_iff (uses : Pixel → ℕ) (k : ℕ) :
    (∀ f, (∑ x, uses x * pooled f x) = k * ∑ p, f p) ↔ ∀ p, coverage uses p = k := by
  constructor
  · intro h p
    have eq := h (fun q => if q = p then 1 else 0)
    rw [weighted] at eq
    simpa using eq
  · intro h f
    simp [weighted, h, Finset.mul_sum]

/-- One reading of the origin alone covers the origin but misses (32,0). -/
theorem uneven :
    let uses : Pixel → ℕ := fun x => if x = 0 then 1 else 0
    0 < coverage uses 0 ∧ coverage uses (32,0) = 0 := by
  intro uses
  constructor
  · exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨(0,0), Finset.mem_univ _, by decide⟩
  · apply Finset.sum_eq_zero
    intro d _
    have far : (32,0) - shift d ≠ 0 := by
      intro h
      have eq : 32 = d.1.val := congrArg (fun x : Pixel => x.1.val) (sub_eq_zero.mp h)
      omega
    exact ite_eq_right far

variable {Cell : Type} [Fintype Cell]

def multiplicity (anchor : Cell → Pixel) (x : Pixel) :=
  (Finset.univ.filter fun c => anchor c = x).card

/-- Count a table entry once per receiving cell that actually reads it. -/
theorem delivered (anchor : Cell → Pixel) (f : Pixel → ℕ) :
    (∑ c, pooled f (anchor c)) = ∑ p, coverage (multiplicity anchor) p * f p := by
  rw [← weighted, ← Finset.sum_fiberwise Finset.univ anchor (fun c => pooled f (anchor c))]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ _c ∈ Finset.univ.filter (fun c => anchor c = x), pooled f x := by
      exact Finset.sum_congr rfl fun c hc => congrArg (pooled f) (Finset.mem_filter.mp hc).2
    _ = _ := by simp [multiplicity]

end Research.TerminalPooling
