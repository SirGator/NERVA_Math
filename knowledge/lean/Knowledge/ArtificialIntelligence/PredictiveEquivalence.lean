import Mathlib

/-!
# Predictive sufficient statistics over a finite set of queries

Sources / inspiration: MATHLIB, CAUSALSTATE, PREDINFO.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.ArtificialIntelligence.PredictiveEquivalence

noncomputable section

def PredictivelyEquivalent (pred : H → Q → ℝ) (a b : H) : Prop := ∀ q, pred a q=pred b q
def PredictiveCode (pred : H → Q → ℝ) (code : H → C) : Prop := ∀ a b, code a=code b → PredictivelyEquivalent pred a b
theorem predictive_equiv_trans (p : H → Q → ℝ) (a b c : H) (h : PredictivelyEquivalent p a b) (k : PredictivelyEquivalent p b c) : PredictivelyEquivalent p a c := by intro q; exact (h q).trans (k q)
theorem decoder_implies_code (pred : H → Q → ℝ) (code : H → C) (dec : C → Q → ℝ) (h : ∀ a q,dec (code a) q=pred a q) : PredictiveCode pred code := by intro a b he q; rw [← h a q,← h b q,he]
theorem prediction_witness_separates (pred : H → Q → ℝ) (code : H → C) (h : PredictiveCode pred code) (a b : H) (q : Q) (hn : pred a q ≠ pred b q) : code a ≠ code b := by intro he; exact hn (h a b he q)

end

end Knowledge.ArtificialIntelligence.PredictiveEquivalence
