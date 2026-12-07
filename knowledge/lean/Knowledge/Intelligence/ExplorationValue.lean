import Mathlib

/-!
# Information value of active discrimination

Sources / inspiration: MATHLIB, CHOLLET, CAUSALSTATE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Intelligence.ExplorationValue

variable {S A O : Type*}
def Separates (observe : S → A → O) (a : A) (s t : S) : Prop := observe s a ≠ observe t a
def PassiveAmbiguity (observe : S → A → O) (a : A) (s t : S) : Prop := observe s a = observe t a
def Distinguishable (observe : S → A → O) (s t : S) : Prop := ∃ a, Separates observe a s t
theorem active_breaks_alias (observe : S → A → O) (a b : A) (s t : S) (ha : PassiveAmbiguity observe a s t) (hb : Separates observe b s t) : Distinguishable observe s t := ⟨b,hb⟩
theorem no_action_no_separation (observe : S → A → O) (s t : S) (h : ∀ a, observe s a = observe t a) : ¬ Distinguishable observe s t := by rintro ⟨a,ha⟩; exact ha (h a)
def DiagnosticPolicyTarget (observe : S → A → O) (choose : S → S → A) : Prop := ∀ s t, Distinguishable observe s t → Separates observe (choose s t) s t

end Knowledge.Intelligence.ExplorationValue
