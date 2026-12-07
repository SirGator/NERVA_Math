import Mathlib

/-!
# Predictive equivalence for finite or arbitrary histories

Sources / inspiration: MATHLIB, CAUSALSTATE, PREDINFO.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.ArtificialIntelligence.PredictiveStates

variable {H F Z : Type*}
def PredictivelyEqual (p : H → F → ℝ) (h k : H) : Prop := ∀ f, p h f = p k f
def Sufficient (p : H → F → ℝ) (z : H → Z) : Prop := ∀ h k, z h = z k → PredictivelyEqual p h k
def NoRedundancy (p : H → F → ℝ) (z : H → Z) : Prop := ∀ h k, PredictivelyEqual p h k → z h = z k
theorem exact_predictive_partition (p : H → F → ℝ) (z : H → Z) (hs : Sufficient p z) (hn : NoRedundancy p z) (h k : H) : z h = z k ↔ PredictivelyEqual p h k := ⟨hs h k, hn h k⟩
theorem prediction_requires_separation (p : H → F → ℝ) (z : H → Z) (hs : Sufficient p z) (h k : H) (f : F) (hd : p h f ≠ p k f) : z h ≠ z k := fun he => hd (hs h k he f)
theorem refine_sufficient (p : H → F → ℝ) (z : H → Z) (hs : Sufficient p z) (extra : H → E) : Sufficient p (fun h => (z h,extra h)) := fun h k he => hs h k (congrArg Prod.fst he)
def MinimalPredictivePartitionTarget (p : H → F → ℝ) (z : H → Z) : Prop := Sufficient p z ∧ NoRedundancy p z

end Knowledge.ArtificialIntelligence.PredictiveStates
