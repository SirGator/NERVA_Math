import Mathlib

/-!
# Signal margins, perturbation and discriminability

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Mathematics.SignalNoise

def margin (a b : ℝ) : ℝ := a-b
def BoundedError (x y ε : ℝ) : Prop := |x-y| ≤ ε
def RobustThreshold (x θ ε : ℝ) : Prop := θ+ε < x
noncomputable def SignalToNoise (signal noise : ℝ) : ℝ := signal/noise
theorem margin_error (a b ea eb : ℝ) : |margin (a+ea) (b+eb)-margin a b| ≤ |ea|+|eb| := by unfold margin; rw [show (a+ea-(b+eb))-(a-b)=ea-eb by ring]; simpa [sub_eq_add_neg] using abs_add_le ea (-eb)
theorem threshold_robust (x y θ ε : ℝ) (h : BoundedError x y ε) (hm : RobustThreshold x θ ε) : θ < y := by unfold BoundedError at h; unfold RobustThreshold at hm; have hu := (abs_le.mp h).2; linarith
theorem distinct_under_noise (a b x y ε : ℝ) (ha : BoundedError a x ε) (hb : BoundedError b y ε) (hm : 2*ε < a-b) : y < x := by unfold BoundedError at *; have h1 := (abs_le.mp ha).2; have h2 := (abs_le.mp hb).1; linarith
theorem snr_scale (s n k : ℝ) (hk : k ≠ 0) : SignalToNoise (k*s) (k*n) = SignalToNoise s n := by unfold SignalToNoise; by_cases hn : n=0; · simp [hn]; · field_simp [hk,hn]
def RobustDecodingTarget (r : S → ℝ) (a b : S) (ε : ℝ) : Prop := 0 ≤ ε ∧ 2*ε < |r a-r b|

end Knowledge.Mathematics.SignalNoise
