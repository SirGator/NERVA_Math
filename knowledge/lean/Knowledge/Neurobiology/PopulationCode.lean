import Mathlib

/-!
# Two-channel population coding and common mode rejection

Sources / inspiration: MATHLIB, MIXED-SELECTIVITY.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.PopulationCode

noncomputable section

def encode (s gain baseline : ℝ) : ℝ × ℝ := (baseline+gain*s,baseline-gain*s)
def difference (r : ℝ × ℝ) : ℝ := r.1-r.2
def total (r : ℝ × ℝ) : ℝ := r.1+r.2
theorem differential_signal (s g b : ℝ) : difference (encode s g b)=2*g*s := by unfold difference encode; ring
theorem total_signal_free (s g b : ℝ) : total (encode s g b)=2*b := by unfold total encode; ring
theorem common_noise_rejected (r : ℝ × ℝ) (e : ℝ) : difference (r.1+e,r.2+e)=difference r := by unfold difference; ring
theorem no_gain_no_code (s t b : ℝ) : encode s 0 b=encode t 0 b := by simp [encode]

end

end Knowledge.Neurobiology.PopulationCode
