import Mathlib

/-!
# Identification of a mechanism by a family of intervention observations

Sources / inspiration: MATHLIB, NERVA-FRAME, ANGLUIN.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Foundations.InterventionIdentification

noncomputable section

def Identifies (measure : H → I → O) (tests : Set I) : Prop := ∀ a b, (∀ i ∈ tests, measure a i = measure b i) → a = b
def Agreement (measure : H → I → O) (tests : Set I) (a b : H) : Prop := ∀ i ∈ tests, measure a i = measure b i
theorem larger_test_family (m : H → I → O) (A B : Set I) (hAB : A ⊆ B) (h : Identifies m A) : Identifies m B := by
  intro a b hab; exact h a b (fun i hi => hab i (hAB hi))
theorem distinguishable_pair_necessary (m : H → I → O) (T : Set I) (h : Identifies m T) (a b : H) (hne : a ≠ b) : ∃ i ∈ T, m a i ≠ m b i := by
  classical
  by_contra hn
  apply hne; apply h a b; intro i hi; by_contra he; exact hn ⟨i,hi,he⟩
theorem empty_tests_cannot_identify (m : H → I → O) (a b : H) (hne : a ≠ b) : ¬ Identifies m ∅ := by
  intro h; apply hne; apply h a b; simp

end

end Knowledge.Foundations.InterventionIdentification
