import Mathlib
import Knowledge.Neurobiology.StructuralEdgeHysteresis
import Knowledge.Foundations.Locality

/-!
# Edge presence stores history in a hysteretic interval

Sources / inspiration: MATHLIB, NERVA-DEFERRED.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.StructuralMemoryBridge

noncomputable section

open Knowledge.Neurobiology.StructuralEdgeHysteresis
open Knowledge.Foundations.Locality
theorem score_only_cannot_recover_edge (lo hi s : ℝ) (hl : lo≤s) (hh : s<hi) : ¬ FactorsThrough (fun _ : Bool => s) (update lo hi s) := by
  exact impossible_local_target _ _ true false rfl (band_retains_history lo hi s hl hh)
theorem repeated_neutral_update (lo hi s : ℝ) (hl : lo≤s) (hh : s<hi) (p : Bool) (n : ℕ) : ((update lo hi s)^[n]) p=p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,stable_band lo hi s p hl hh]

end

end Knowledge.CrossDomain.StructuralMemoryBridge
