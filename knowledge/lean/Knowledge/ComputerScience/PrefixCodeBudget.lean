import Mathlib

/-!
# Distinct encoded histories and bounded binary code spaces

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.ComputerScience.PrefixCodeBudget

noncomputable section

def ExactDecode (enc : H → C) (dec : C → H) : Prop := ∀ h, dec (enc h)=h
theorem exact_implies_injective (enc : H → C) (dec : C → H) (h : ExactDecode enc dec) : Function.Injective enc := by
  intro a b hab; rw [← h a,← h b,hab]
theorem finite_encoding_bound [Fintype H] [Fintype C] (enc : H → C) (dec : C → H) (h : ExactDecode enc dec) : Fintype.card H ≤ Fintype.card C := Fintype.card_le_of_injective enc (exact_implies_injective enc dec h)
theorem binary_budget [Fintype H] (n : ℕ) (enc : H → (Fin n → Bool)) (dec : (Fin n → Bool) → H) (h : ExactDecode enc dec) : Fintype.card H ≤ 2^n := by
  simpa using finite_encoding_bound enc dec h

end

end Knowledge.ComputerScience.PrefixCodeBudget
