module

public import NERVA.Dynamics.RuleCombinations
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Comparing a role interaction on two disjoint sets of instructions

Use all four verbs and all four position words once per role and split.
An observation is a single coordinate of the activity at a common time.
No classifier is fitted to the observed population.
-/

@[expose] public section
noncomputable section
namespace NERVA.Dynamics.RulePatterns

abbrev Responses := Fin 4 → Fin 4 → ℝ

/-- Twice this quantity is the difference of the two role means on
the eight common instructions of RuleCombinations. -/
def common (z : Responses) : ℝ :=
  (z 0 0 - z 0 1 + z 1 1 - z 1 2 + z 2 2 - z 2 3 + z 3 3 - z 3 0) / 8

def other (z : Responses) : ℝ :=
  (z 0 2 - z 0 3 + z 1 3 - z 1 0 + z 2 0 - z 2 1 + z 3 1 - z 3 2) / 8

/-- Arbitrary main effects, including constant offsets, cancel separately
on each split. The claim is about the features being measured. -/
theorem cancel (z : Responses) (v k : Fin 4 → ℝ) :
    common (fun i j => z i j + v i + k j) = common z ∧
    other (fun i j => z i j + v i + k j) = other z := by
  constructor
  · unfold common
    ring
  · unfold other
    ring

variable {ι : Type*}

def energy (s : Finset ι) (x : ι → ℝ) : ℝ := ∑ i ∈ s, (x i)^2

/-- Agreement uses no fitted decoder. A population with no contrast
on either side has zero agreement by convention. -/
def agreement (s : Finset ι) (a b : ι → ℝ) : ℝ :=
  (2 * ∑ i ∈ s, a i * b i) / (energy s a + energy s b)

def shared (a b : ι → ℝ) (i : ι) := (a i + b i) / 2
def specific (a b : ι → ℝ) (i : ι) := (a i - b i) / 2

/-- A common signed role pattern and a split-dependent pattern contribute
with opposite signs. This equality also holds at zero total energy. -/
theorem decompose (s : Finset ι) (a b : ι → ℝ) :
    agreement s a b =
      (energy s (shared a b) - energy s (specific a b)) /
      (energy s (shared a b) + energy s (specific a b)) := by
  have num : energy s (shared a b) - energy s (specific a b) =
      ∑ i ∈ s, a i * b i := by
    unfold energy shared specific
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have den : energy s (shared a b) + energy s (specific a b) =
      (energy s a + energy s b) / 2 := by
    unfold energy shared specific
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, div_eq_mul_inv,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold agreement
  rw [num, den, div_div_eq_mul_div, mul_comm (2:ℝ)]

theorem positive_iff (s : Finset ι) (a b : ι → ℝ) :
    0 < agreement s a b ↔
    energy s (specific a b) < energy s (shared a b) := by
  rw [decompose]
  have nn (x : ι → ℝ) : 0 ≤ energy s x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx := nn (shared a b)
  have hy := nn (specific a b)
  constructor
  · intro h
    by_contra! hle
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hle) (add_nonneg hx hy))) h
  · intro h
    exact div_pos (sub_pos.mpr h) (by linarith)

theorem bounded (s : Finset ι) (a b : ι → ℝ) :
    -1 ≤ agreement s a b ∧ agreement s a b ≤ 1 := by
  rw [decompose]
  have nn (x : ι → ℝ) : 0 ≤ energy s x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx := nn (shared a b)
  have hy := nn (specific a b)
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · rw [← h, div_zero]
    norm_num
  · exact ⟨(le_div_iff₀ h).mpr (by linarith), (div_le_iff₀ h).mpr (by linarith)⟩

end NERVA.Dynamics.RulePatterns
end
end
