import Mathlib
import Knowledge.Mathematics.DetailedBalance

/-!
# Stationarity need not imply useful acquisition or correct sampling

Sources / inspiration: MATHLIB, SYNAPTIC-SAMPLING, PLASTICITY.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Counterexamples.StationarityVsLearning

open Knowledge.Mathematics.DetailedBalance
theorem zero_rates_every_state_stationary (p : ℝ) : advance 0 0 p=p := by unfold advance; ring
theorem distinct_stationary_states : advance 0 0 0=0 ∧ advance 0 0 1=1 ∧ (0:ℝ)≠1 := by norm_num [advance]
theorem balanced_not_mixing : Balanced 0 0 (1/2) ∧ ¬ MixingTarget 0 0 := by norm_num [Balanced,MixingTarget]
theorem nonzero_rates_wrong_target : ¬ Balanced 1 1 (1/4) := by norm_num [Balanced]

end Knowledge.Counterexamples.StationarityVsLearning
