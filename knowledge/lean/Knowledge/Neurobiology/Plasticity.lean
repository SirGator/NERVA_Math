import Mathlib

/-!
# STDP, eligibility, metaplasticity and bounded weight changes

Sources / inspiration: STDP, ELIGIBILITY, NERVA-CORE, NERVA-HORIZON.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Neurobiology.Plasticity

noncomputable def stdp (aPlus aMinus τPlus τMinus dt : ℝ) : ℝ :=
  if 0 < dt then aPlus*Real.exp (-dt/τPlus) else if dt < 0 then -aMinus*Real.exp (dt/τMinus) else 0

def eligibility (ρ old event : ℝ) : ℝ := ρ*old+event

def modulatedUpdate (η e modulator : ℝ) : ℝ := η*e*modulator

def hebb (η pre post : ℝ) : ℝ := η*pre*post

def oja (η w pre post : ℝ) : ℝ := η*post*(pre-post*w)

def bcm (η pre post θ : ℝ) : ℝ := η*pre*post*(post-θ)

noncomputable def softUpdate (lo hi w δ : ℝ) : ℝ := if 0 ≤ δ then w+δ*(hi-w) else w+δ*(w-lo)

def depressionPressure (η d θ trace : ℝ) : ℝ := -η*d*max 0 (θ-trace)

theorem stdp_zero (a b t u : ℝ) : stdp a b t u 0 = 0 := by simp [stdp]

theorem stdp_positive (a b t u dt : ℝ) (ha : 0 < a) (hd : 0 < dt) : 0 < stdp a b t u dt := by simp [stdp,hd,ha,Real.exp_pos]

theorem stdp_negative (a b t u dt : ℝ) (hb : 0 < b) (hd : dt < 0) : stdp a b t u dt < 0 := by
  simp [stdp,hd,not_lt.mpr hd.le, mul_neg_of_neg_of_pos (neg_neg_of_pos hb) (Real.exp_pos _)]

theorem no_event_decay (ρ old : ℝ) : eligibility ρ old 0 = ρ*old := by simp [eligibility]

theorem modulation_zero (η e : ℝ) : modulatedUpdate η e 0 = 0 := by simp [modulatedUpdate]

theorem eligibility_zero (η m : ℝ) : modulatedUpdate η 0 m = 0 := by simp [modulatedUpdate]

theorem hebb_zero_pre (η post : ℝ) : hebb η 0 post = 0 := by simp [hebb]

theorem bcm_threshold (η pre θ : ℝ) : bcm η pre θ θ = 0 := by simp [bcm]

theorem soft_update_zero (lo hi w : ℝ) : softUpdate lo hi w 0 = w := by simp [softUpdate]

theorem soft_update_up (lo hi w δ : ℝ) (hδ : 0 ≤ δ) (hw : w ≤ hi) : w ≤ softUpdate lo hi w δ := by
  simp only [softUpdate,if_pos hδ]; nlinarith [mul_nonneg hδ (sub_nonneg.mpr hw)]

theorem depression_inactive_above_threshold (η d θ t : ℝ) (h : θ ≤ t) : depressionPressure η d θ t = 0 := by
  simp [depressionPressure, max_eq_left (sub_nonpos.mpr h)]

theorem depression_strict_below_threshold (η d θ t : ℝ) (he : 0 < η) (hd : 0 < d) (ht : t < θ) : depressionPressure η d θ t < 0 := by
  rw [depressionPressure, max_eq_right (sub_nonneg.mpr ht.le)]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos he) hd) (sub_pos.mpr ht)

def MaskedKernelExpectationClaim (actual expected : ℝ) : Prop := actual = expected

def LocalMetaplasticityTarget (θ : S → ℝ) (step : S → X → S) : Prop := ∃ s x, θ (step s x) ≠ θ s

end Knowledge.Neurobiology.Plasticity
