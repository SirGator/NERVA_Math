import Mathlib
import Knowledge.Neurobiology.CompensatingConductances
import Knowledge.Foundations.Locality

/-!
# Observational degeneracy and intervention-based disambiguation

Sources / inspiration: MATHLIB, COMPENSATION, EFFECTOME.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.CompensationIdentifiability

open Knowledge.Neurobiology.CompensatingConductances
open Knowledge.Foundations.Locality
def observe (r₁ r₂ : ℝ) (g : ℝ × ℝ) : ℝ := drive g.1 g.2 r₁ r₂
theorem baseline_collision (g₁ g₂ r₁ r₂ k : ℝ) : observe r₁ r₂ (compensated g₁ g₂ r₁ r₂ k)=observe r₁ r₂ (g₁,g₂) := compensation_preserves_drive _ _ _ _ _
theorem baseline_cannot_recover_conductance (g₁ g₂ r₁ r₂ k : ℝ) (h : k*r₂≠0) : ¬ FactorsThrough (observe r₁ r₂) (fun g : ℝ × ℝ => g.1) := by exact impossible_local_target _ _ (compensated g₁ g₂ r₁ r₂ k) (g₁,g₂) (baseline_collision _ _ _ _ _) (compensation_distinct _ _ _ _ _ h)
theorem intervention_separates (g₁ g₂ r₁ r₂ k s₁ s₂ : ℝ) (h : k*(r₂*s₁-r₁*s₂)≠0) : observe s₁ s₂ (compensated g₁ g₂ r₁ r₂ k)≠observe s₁ s₂ (g₁,g₂) := by intro he; apply h; rw [← changed_context_exposes]; change observe s₁ s₂ (compensated g₁ g₂ r₁ r₂ k)-observe s₁ s₂ (g₁,g₂)=0; rw [he,sub_self]
def CausalConductanceRecoveryTarget (r₁ r₂ s₁ s₂ : ℝ) : Prop := Function.Injective (fun g : ℝ × ℝ => (observe r₁ r₂ g,observe s₁ s₂ g))

end Knowledge.CrossDomain.CompensationIdentifiability
