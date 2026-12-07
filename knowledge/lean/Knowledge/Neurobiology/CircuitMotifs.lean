import Mathlib

/-!
# Feedforward inhibition, disinhibition and coincidence

Sources / inspiration: INHIBITION, DENDRITES, DEGENERACY.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.CircuitMotifs

def feedforward (excit inhibitory x : ℝ) : ℝ := (excit-inhibitory)*x
def disinhibit (baseline inhibition disinhibition : ℝ) : ℝ := baseline-max 0 (inhibition-disinhibition)
def coincidence (x y θ : ℝ) : Prop := θ ≤ x+y
noncomputable def divisiveGain (x inhibition : ℝ) : ℝ := x/(1+inhibition)
def bilateral (a b x y : ℝ) : ℝ × ℝ := (a*x-b*y,a*y-b*x)

theorem matched_feedforward_zero (w x : ℝ) : feedforward w w x = 0 := by simp [feedforward]
theorem disinhibition_upper (b i d : ℝ) : disinhibit b i d ≤ b := by unfold disinhibit; linarith [le_max_left (0:ℝ) (i-d)]
theorem complete_disinhibition (b i d : ℝ) (h : i ≤ d) : disinhibit b i d = b := by simp [disinhibit,max_eq_left (sub_nonpos.mpr h)]
theorem joint_threshold (x y θ : ℝ) (hx : x < θ) (hy : y < θ) (hxy : θ ≤ x+y) : ¬ coincidence x 0 θ ∧ ¬ coincidence 0 y θ ∧ coincidence x y θ := by simp [coincidence,not_le, hx,hy,hxy]
theorem bilateral_difference (a b x y : ℝ) : (bilateral a b x y).1-(bilateral a b x y).2 = (a+b)*(x-y) := by simp [bilateral]; ring
theorem divisive_gain_le (x i : ℝ) (hx : 0 ≤ x) (hi : 0 ≤ i) : divisiveGain x i ≤ x := by unfold divisiveGain; apply (div_le_iff₀ (by linarith : 0 < 1+i)).2; nlinarith [mul_nonneg hx hi]
def ContextGatedCircuitTarget (f : X → C → Y) : Prop := ∃ x a b, f x a ≠ f x b

end Knowledge.Neurobiology.CircuitMotifs
