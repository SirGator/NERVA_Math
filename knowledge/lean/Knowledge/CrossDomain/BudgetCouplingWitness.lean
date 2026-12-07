import Mathlib
import Knowledge.Neurobiology.CompetitiveNormalization
import Knowledge.Foundations.Locality

/-!
# Local update information versus normalization-induced coupling

Sources / inspiration: MATHLIB, NERVA-COUPLING, NERVA-CORE.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.BudgetCouplingWitness

open Knowledge.Neurobiology.CompetitiveNormalization
open Knowledge.Foundations.Locality
def localWeight (s : ℝ × ℝ) : ℝ := s.1
def globalUpdate (B : ℝ) (s : ℝ × ℝ) : ℝ := (normalize B s.1 s.2).1
theorem same_weight_different_update : globalUpdate 1 (1,1) ≠ globalUpdate 1 (1,3) := by norm_num [globalUpdate,normalize]
theorem weight_only_insufficient : ¬ FactorsThrough localWeight (globalUpdate 1) := impossible_local_target _ _ (1,1) (1,3) rfl same_weight_different_update
theorem denominator_sufficient (B : ℝ) : FactorsThrough (fun s : ℝ × ℝ => (s.1,s.1+s.2)) (globalUpdate B) := ⟨fun o => B*o.1/o.2,by intro s; rfl⟩
def LocalBudgetApproximationTarget (B ε : ℝ) (f : ℝ → ℝ) : Prop := ∀ s : ℝ × ℝ, |f s.1-globalUpdate B s|≤ε

end Knowledge.CrossDomain.BudgetCouplingWitness
