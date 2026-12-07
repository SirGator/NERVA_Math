import Mathlib

/-!
# Latent-label permutation ambiguity and prediction invariance

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.ArtificialIntelligence.UnsupervisedPermutation

noncomputable section

def ObservableModel (encode : X → Z) (decode : Z → Y) := decode ∘ encode
def relabelEncoder (e : Z ≃ W) (f : X → Z) := e ∘ f
def relabelDecoder (e : Z ≃ W) (g : Z → Y) := g ∘ e.symm
theorem relabel_invisible (e : Z ≃ W) (f : X → Z) (g : Z → Y) : ObservableModel (relabelEncoder e f) (relabelDecoder e g) = ObservableModel f g := by
  funext x; simp [ObservableModel,relabelEncoder,relabelDecoder]
theorem label_identity_not_necessary : ∃ f g : Bool → Bool, f ≠ g ∧ ObservableModel f f = ObservableModel g g := by
  refine ⟨id,Bool.not,?_,?_⟩
  · intro h; have hh := congrFun h true; simp at hh
  · funext b; cases b <;> rfl

end

end Knowledge.ArtificialIntelligence.UnsupervisedPermutation
