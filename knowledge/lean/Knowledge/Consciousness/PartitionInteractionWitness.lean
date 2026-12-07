import Mathlib

/-!
# Functional interaction across a partition, not integrated information itself

Sources / inspiration: MATHLIB, IIT, AI-CONSCIOUSNESS.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Consciousness.PartitionInteractionWitness

def mixedDifference (f : A → B → ℝ) (a a' : A) (b b' : B) : ℝ := f a b-f a' b-f a b'+f a' b'
def AdditiveAcrossCut (f : A → B → ℝ) : Prop := ∃ g : A → ℝ, ∃ h : B → ℝ, ∀ a b, f a b=g a+h b
theorem additive_zero_mixed (f : A → B → ℝ) (h : AdditiveAcrossCut f) (a a' : A) (b b' : B) : mixedDifference f a a' b b'=0 := by obtain ⟨g,k,hg⟩ := h; unfold mixedDifference; simp only [hg]; ring
theorem interaction_refutes_additivity (f : A → B → ℝ) (a a' : A) (b b' : B) (h : mixedDifference f a a' b b'≠0) : ¬ AdditiveAcrossCut f := by intro hf; exact h (additive_zero_mixed f hf _ _ _ _)
theorem multiplicative_mixed (a a' b b' : ℝ) : mixedDifference (fun x y : ℝ => x*y) a a' b b'=(a-a')*(b-b') := by unfold mixedDifference; ring
def CrossCutIntegrationProxyTarget (f : A → B → ℝ) (δ : ℝ) : Prop := ∃ a a' b b', δ≤|mixedDifference f a a' b b'|

end Knowledge.Consciousness.PartitionInteractionWitness
