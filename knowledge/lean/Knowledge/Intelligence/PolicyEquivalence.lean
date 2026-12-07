import Mathlib
import Knowledge.Foundations.Locality

/-!
# Action-equivalent observations and information requirements for decisions

Sources / inspiration: MATHLIB, LEGG.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Intelligence.PolicyEquivalence

noncomputable section

open Knowledge.Foundations.Locality
def CanImplement (observe : S → O) (optimal : S → A) : Prop := FactorsThrough observe optimal
theorem policy_information_limit (observe : S → O) (optimal : S → A) (a b : S) (h : observe a=observe b) (ha : optimal a≠optimal b) : ¬ CanImplement observe optimal := impossible_local_target observe optimal a b h ha
theorem injective_observation_sufficient [Nonempty A] (observe : S → O) (optimal : S → A) (h : Function.Injective observe) : CanImplement observe optimal := by
  classical
  refine ⟨fun o => if ho : ∃ s, observe s=o then optimal (Classical.choose ho) else Classical.choice inferInstance,?_⟩
  intro s
  have he : ∃ a, observe a=observe s := ⟨s,rfl⟩
  rw [dif_pos he]
  rw [h (Classical.choose_spec he)]

end

end Knowledge.Intelligence.PolicyEquivalence
