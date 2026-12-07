import Mathlib

/-!
# Distinguishing actual behavior and possible consequences

Sources / inspiration: MATHLIB, EFFECTOME, LEGG.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Intelligence.CounterfactualActions

noncomputable section

def EquivalentOn (f g : S → A → S) (policy : S → A) : Prop := ∀ s, f s (policy s)=g s (policy s)
def EquivalentAll (f g : S → A → S) : Prop := ∀ s a, f s a=g s a
theorem all_implies_on (f g : S → A → S) (p : S → A) (h : EquivalentAll f g) : EquivalentOn f g p := by intro s; exact h s (p s)
theorem policy_hides_dynamics : EquivalentOn (fun s a : Bool => s && a) (fun _ _ : Bool => false) (fun _ => false) ∧ ¬ EquivalentAll (fun s a : Bool => s && a) (fun _ _ : Bool => false) := by
  constructor
  · intro s; cases s <;> decide
  · intro h; have hh := h true true; cases hh

end

end Knowledge.Intelligence.CounterfactualActions
