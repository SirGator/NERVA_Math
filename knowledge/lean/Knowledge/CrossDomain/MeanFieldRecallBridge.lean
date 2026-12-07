import Mathlib
import Knowledge.Emergence.MeanFieldFixedPoints
import Knowledge.Foundations.Locality

/-!
# Shared input can allow two internally distinct fixed responses

Sources / inspiration: MATHLIB, HOPFIELD, NERVA-FRAME.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.CrossDomain.MeanFieldRecallBridge

noncomputable section

open Knowledge.Emergence.MeanFieldFixedPoints
open Knowledge.Foundations.Locality
theorem input_only_cannot_decode_bistable_state (t k d : ℝ) (h0 : d<t) (h1 : t≤k+d) : ¬FactorsThrough (fun _ : ℝ => d) (step t k d) := by
  apply impossible_local_target _ _ 0 1 rfl
  rw [zero_fixed t k d h0,one_fixed t k d h1]; norm_num
theorem fixed_states_are_separated (t k d : ℝ) (h0 : d<t) (h1 : t≤k+d) : |step t k d 1-step t k d 0|=1 := by
  rw [zero_fixed t k d h0,one_fixed t k d h1]; norm_num

end

end Knowledge.CrossDomain.MeanFieldRecallBridge
