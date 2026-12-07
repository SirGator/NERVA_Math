import Mathlib

/-!
# Action abstraction preserves success only under target consistency

Sources / inspiration: MATHLIB, CHOLLET, NERVA-FRAME.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Intelligence.ActionAbstraction

noncomputable section

def ActionSound (abstract : A → C) (success : S → A → Prop) : Prop := ∀ s a b, abstract a=abstract b → (success s a ↔ success s b)
theorem action_refinement (f : A → C) (g : A → D) (success : S → A → Prop) (h : ActionSound f success) : ActionSound (fun a => (f a,g a)) success := by intro s a b he; exact h s a b (congrArg Prod.fst he)
theorem invalid_abstraction (f : A → C) (success : S → A → Prop) (s : S) (a b : A) (he : f a=f b) (ha : success s a) (hb : ¬success s b) : ¬ActionSound f success := by intro h; exact hb ((h s a b he).mp ha)

end

end Knowledge.Intelligence.ActionAbstraction
