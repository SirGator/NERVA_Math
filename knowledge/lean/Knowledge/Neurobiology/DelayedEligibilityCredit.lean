import Mathlib

/-!
# Eligibility decay with a later local modulator

Sources / inspiration: MATHLIB, ELIGIBILITY.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.DelayedEligibilityCredit

noncomputable section

def trace (q e : ℝ) (lag : ℕ) := q^lag*e
def update (η m q e : ℝ) (lag : ℕ) := η*m*trace q e lag
theorem next_lag (q e : ℝ) (n : ℕ) : trace q e (n+1)=q*trace q e n := by unfold trace; rw [pow_succ]; ring
theorem modulator_zero (η q e : ℝ) (n : ℕ) : update η 0 q e n=0 := by simp [update]
theorem opposing_modulator (η m q e : ℝ) (n : ℕ) : update η (-m) q e n= -update η m q e n := by unfold update; ring
theorem decay_credit (η m q e : ℝ) (n : ℕ) : update η m q e (n+1)=q*update η m q e n := by unfold update; rw [next_lag]; ring

end

end Knowledge.Neurobiology.DelayedEligibilityCredit
