import Mathlib

/-!
# Distinction by action-conditioned observations

Sources / inspiration: MATHLIB, CHOLLET.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Intelligence.SensorimotorIdentifiability

noncomputable section

def Indistinguishable (obs : S → A → O) (x y : S) : Prop := ∀ a,obs x a=obs y a
def PassiveAmbiguity (obs : S → A → O) (x y : S) (a : A) : Prop := x≠y ∧ obs x a=obs y a
theorem action_witness (obs : S → A → O) (x y : S) (a : A) (h : obs x a≠obs y a) : ¬Indistinguishable obs x y := by intro hi; exact h (hi a)
theorem no_action_decoder (obs : S → A → O) (x y : S) (h : Indistinguishable obs x y) (hn : x≠y) (a : A) (dec : O → S) : ¬(dec (obs x a)=x ∧ dec (obs y a)=y) := by
  rintro ⟨hx,hy⟩; apply hn; rw [← hx,← hy,h a]

end

end Knowledge.Intelligence.SensorimotorIdentifiability
