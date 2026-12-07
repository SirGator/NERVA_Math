import Mathlib
import Knowledge.Neurobiology.TwoCompartmentExchange
import Knowledge.Foundations.Locality

/-!
# A passive coupling coefficient can destroy differential representations

Sources / inspiration: MATHLIB, DENDRITES, NERVA-COUPLING.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.CrossDomain.CompartmentSignalBridge

noncomputable section

open Knowledge.Neurobiology.TwoCompartmentExchange
open Knowledge.Foundations.Locality
def output (a k : ℝ) (p : ℝ × ℝ) := (firstStep a k p.1 p.2,secondStep a k p.1 p.2)
theorem equalized_compartments_collide (k : ℝ) : output (2*k) k (1,0)=output (2*k) k (0,1) := by
  apply Prod.ext <;> simp [output,firstStep,secondStep] <;> ring
theorem erased_difference_cannot_be_read (k : ℝ) : ¬FactorsThrough (output (2*k) k) (fun p => p.1-p.2) := by
  apply impossible_local_target _ _ (1,0) (0,1) (equalized_compartments_collide k)
  norm_num

end

end Knowledge.CrossDomain.CompartmentSignalBridge
