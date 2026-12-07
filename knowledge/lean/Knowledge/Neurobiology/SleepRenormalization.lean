import Mathlib

/-!
# Uniform synaptic downscaling and relative versus absolute memory

Sources / inspiration: MATHLIB, SLEEP-HOMEOSTASIS, ZENKE.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Neurobiology.SleepRenormalization

def scale (q w : ℝ) : ℝ := q*w
theorem downscale_order (q x y : ℝ) (hq : 0 < q) (h : x < y) : scale q x < scale q y := by unfold scale; exact mul_lt_mul_of_pos_left h hq
theorem downscale_gap (q x y : ℝ) : scale q x-scale q y = q*(x-y) := by unfold scale; ring
theorem downscale_reduces_positive (q w : ℝ) (hq : q < 1) (hw : 0 < w) : scale q w < w := by unfold scale; nlinarith [mul_pos (sub_pos.mpr hq) hw]
theorem uniform_scaling_ratio (q a b : ℝ) (hq : q ≠ 0) (hb : b ≠ 0) : scale q a / scale q b = a/b := by unfold scale; field_simp [hq,hb]
def SelectiveSleepTarget (before after : I → ℝ) (important : Set I) (δ : ℝ) : Prop := ∀ i ∈ important, |after i-before i| ≤ δ

end Knowledge.Neurobiology.SleepRenormalization
