module

public import Mathlib

@[expose] public section

/-! LR-0074 · NSCRD. Common units and simultaneous resource constraints for a specified path. -/
namespace Research.Scaling.RegionalCoupling
open scoped NNReal

abbrev Mass := Fin 5 → ℝ≥0

def compensates (feasible : Set Mass) (i : Fin 5) (δ : ℝ≥0) (m m' : Mass) : Prop :=
  m ∈ feasible ∧ m' ∈ feasible ∧ 0 < δ ∧ m' i + δ = m i ∧ ∑ j, m' j = ∑ j, m j

theorem shared_capacity {I : Type*} [Fintype I] (d a : I → ℝ≥0) (budget : ℝ≥0)
    (served : ∀ i, d i ≤ a i) (within : ∑ i, a i ≤ budget) : ∑ i, d i ≤ budget :=
  le_trans (Finset.sum_le_sum fun i _ => served i) within

theorem serial_bound {d a b c : ℕ} (through : d ≤ a) (first : a ≤ b) (second : a ≤ c) :
    d ≤ min b c := le_min (through.trans first) (through.trans second)

theorem no_single_ratio : ¬ ∃ f : ℕ → ℕ, ∀ vision load : ℕ,
    0 < vision → 0 < load → f vision = vision * load := by
  rintro ⟨f,h⟩
  have := h 1 1 (by decide) (by decide)
  have := h 1 2 (by decide) (by decide)
  omega

theorem separate_fails_joint : (2 ≤ 3 ∧ 2 ≤ 3) ∧ ¬ (2+2 ≤ 3) := by decide

def leastRelay (feasible : Set Mass) (m : Mass) (r : ℝ≥0) : Prop :=
  IsLeast {x | Function.update m 1 x ∈ feasible} r

theorem isolated_minimum (feasible : Set Mass) (m : Mass) (r s : ℝ≥0)
    (hr : leastRelay feasible m r) (hs : leastRelay feasible m s) : r = s :=
  IsLeast.unique hr hs

theorem compensation_can_fail :
    ¬ ∃ m m' : Mass, compensates {m} 1 1 m m' := by
  rintro ⟨m, m', _, h, _, eq, _⟩
  obtain rfl : m' = m := h
  exact (ne_of_gt (lt_add_of_pos_right (m' 1) zero_lt_one)) eq

end Research.Scaling.RegionalCoupling
