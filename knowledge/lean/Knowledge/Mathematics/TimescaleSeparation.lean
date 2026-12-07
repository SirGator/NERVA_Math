import Mathlib

/-!
# Coupled relaxation and conserved weighted memory

Sources / inspiration: MATHLIB, BENNA, CLS.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Mathematics.TimescaleSeparation

def fastStep (a w m : ℝ) : ℝ := w-a*(w-m)
def slowStep (b w m : ℝ) : ℝ := m+b*(w-m)
def weightedTrace (a b w m : ℝ) : ℝ := b*w+a*m
def difference (w m : ℝ) : ℝ := w-m
theorem difference_multiplier (a b w m : ℝ) : fastStep a w m - slowStep b w m = (1-a-b)*(w-m) := by unfold fastStep slowStep; ring
theorem conserved_trace (a b w m : ℝ) : weightedTrace a b (fastStep a w m) (slowStep b w m) = weightedTrace a b w m := by unfold weightedTrace fastStep slowStep; ring
theorem fixed_diagonal (a b x : ℝ) : fastStep a x x = x ∧ slowStep b x x = x := by simp [fastStep,slowStep]
theorem fast_convex (a w m L U : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hw : L ≤ w ∧ w ≤ U) (hm : L ≤ m ∧ m ≤ U) : L ≤ fastStep a w m ∧ fastStep a w m ≤ U := by unfold fastStep; constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr hm.1),mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hw.1),mul_nonneg ha (sub_nonneg.mpr hm.2),mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hw.2)]
theorem contract_difference (a b w m q : ℝ) (h : |1-a-b| ≤ q) : |fastStep a w m-slowStep b w m| ≤ q*|w-m| := by rw [difference_multiplier,abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
def DurableUnderDriveTarget (step : ℝ × ℝ → ℝ → ℝ × ℝ) (read : ℝ × ℝ → ℝ) (d : ℝ) : Prop := ∃ x y, d ≤ |read x-read y| ∧ ∀ u, d ≤ |read (step x u)-read (step y u)|

end Knowledge.Mathematics.TimescaleSeparation
