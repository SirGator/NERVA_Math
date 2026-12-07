import Mathlib

/-!
# Concrete counterexamples to scalar readout and perfect reconstruction proxies

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Counterexamples.HiddenInformationWitnesses

noncomputable section

theorem equal_sum_distinct_states : (1:ℝ)+0=0+1 ∧ ((1:ℝ),(0:ℝ))≠(0,1) := by constructor <;> norm_num
theorem equal_output_different_jacobian_toy : (fun x : ℝ => x) 0=(fun x : ℝ => 2*x) 0 ∧ (fun x : ℝ => x) 1≠(fun x : ℝ => 2*x) 1 := by norm_num
theorem predictive_compression_can_discard : (fun x : Bool × Bool => x.1) (true,false)=(fun x : Bool × Bool => x.1) (true,true) ∧ (true,false)≠(true,true) := by decide

end

end Knowledge.Counterexamples.HiddenInformationWitnesses
