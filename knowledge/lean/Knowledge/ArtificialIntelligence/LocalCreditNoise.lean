import Mathlib

/-!
# Local credit estimation with additive noise and bias

Sources / inspiration: MATHLIB, ELIGIBILITY, NERVA-RATEFIX.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.LocalCreditNoise

def estimate (truth bias noise : ℝ) : ℝ := truth+bias+noise
def update (η eligibility signal : ℝ) : ℝ := η*eligibility*signal
theorem update_error (η e truth bias noise : ℝ) : update η e (estimate truth bias noise)-update η e truth = η*e*(bias+noise) := by unfold update estimate; ring
theorem eligibility_zero (η signal : ℝ) : update η 0 signal=0 := by simp [update]
theorem canceling_noise (η e truth n : ℝ) : update η e (estimate truth 0 n)+update η e (estimate truth 0 (-n))=2*update η e truth := by unfold estimate update; ring
theorem bias_accumulates_pair (η e truth bias n : ℝ) : update η e (estimate truth bias n)+update η e (estimate truth bias (-n))-2*update η e truth=2*η*e*bias := by unfold estimate update; ring
def UnbiasedLocalCreditTarget (truth : S → ℝ) (localSignal : S → ℝ) : Prop := ∀ s, localSignal s=truth s

end Knowledge.ArtificialIntelligence.LocalCreditNoise
