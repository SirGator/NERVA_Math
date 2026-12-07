import Mathlib
import Knowledge.Neurobiology.WeightTurnover

/-!
# Conservation of total weight is not conservation of a selective readout

Sources / inspiration: MATHLIB, ENGRAM, NERVA-HORIZON.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.ConsolidationTurnoverBridge

noncomputable section

open Knowledge.Neurobiology.WeightTurnover
def selective (a b : ℝ) (s : ℝ × ℝ) : ℝ := a*s.1+b*s.2
theorem selective_change (a b d : ℝ) (s : ℝ × ℝ) : selective a b (replace s d)-selective a b s=(b-a)*d := by unfold selective replace; ring
theorem equal_sensitivity_preserves (a d : ℝ) (s : ℝ × ℝ) : selective a a (replace s d)=selective a a s := by have h := selective_change a a d s; linarith
theorem conservation_not_selectivity : mass (replace (1,0) 1)=mass (1,0) ∧ selective 1 0 (replace (1,0) 1)≠selective 1 0 (1,0) := by norm_num [mass,replace,selective]

end

end Knowledge.CrossDomain.ConsolidationTurnoverBridge
