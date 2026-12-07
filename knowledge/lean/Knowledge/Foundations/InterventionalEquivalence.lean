import Mathlib

/-!
# Observations versus interventions

Sources / inspiration: MATHLIB, EFFECTOME.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Foundations.InterventionalEquivalence

variable {M U A Y : Type*}
def ObservationalAgreement (obs : M → U → Y) (m n : M) : Prop := ∀ u, obs m u = obs n u
def InterventionalAgreement (act : M → A → U → Y) (m n : M) : Prop := ∀ a u, act m a u = act n a u
def IdentifiesEffect (obs : M → U → Y) (act : M → A → U → Y) : Prop := ∀ m n, ObservationalAgreement obs m n → InterventionalAgreement act m n
theorem nonidentifiable (obs : M → U → Y) (act : M → A → U → Y) (m n : M) (a : A) (u : U) (ho : ObservationalAgreement obs m n) (ha : act m a u ≠ act n a u) : ¬ IdentifiesEffect obs act := fun h => ha (h m n ho a u)
def HasEffect (act : M → A → U → Y) (m : M) (a b : A) : Prop := ∃ u, act m a u ≠ act m b u
theorem effect_symmetric (act : M → A → U → Y) (m : M) (a b : A) (h : HasEffect act m a b) : HasEffect act m b a := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, Ne.symm hu⟩
theorem no_self_effect (act : M → A → U → Y) (m : M) (a : A) : ¬ HasEffect act m a a := by
  rintro ⟨u, hu⟩; exact hu rfl
def InterventionDesignTarget (obs : M → U → Y) (act : M → A → U → Y) : Prop := IdentifiesEffect obs act

end Knowledge.Foundations.InterventionalEquivalence
