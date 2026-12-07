import Mathlib

/-!
# Operational access robust to a family of disturbances

Sources / inspiration: MATHLIB, GNWT, PCI.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Consciousness.AccessUnderPerturbation

noncomputable section

def Accessible (read : S → O) (goal : O) (s : S) : Prop := read s=goal
def RobustAccess (read : S → O) (goal : O) (s : S) (perturb : Set (S → S)) : Prop := ∀ f ∈ perturb, Accessible read goal (f s)
theorem robust_contains_baseline (r : S → O) (g : O) (s : S) (P : Set (S → S)) (h : RobustAccess r g s P) (hi : id∈P) : Accessible r g s := h id hi
theorem shrink_perturbation_family (r : S → O) (g : O) (s : S) (P Q : Set (S → S)) (h : RobustAccess r g s Q) (hsub : P⊆Q) : RobustAccess r g s P := by intro f hf; exact h f (hsub hf)
def ExperienceLinkHypothesis (access experience : S → Prop) : Prop := ∀ s, access s → experience s

end

end Knowledge.Consciousness.AccessUnderPerturbation
