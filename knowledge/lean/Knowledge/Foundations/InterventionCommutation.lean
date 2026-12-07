import Mathlib

/-!
# Order sensitivity of causal interventions

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Foundations.InterventionCommutation

noncomputable section

def Commute (f g : S → S) : Prop := ∀ s, f (g s) = g (f s)
def ObservableCommute (r : S → Y) (f g : S → S) : Prop := ∀ s, r (f (g s)) = r (g (f s))
theorem commute_observable (r : S → Y) (f g : S → S) (h : Commute f g) : ObservableCommute r f g := by
  intro s; rw [h s]
theorem injective_observation_reflects (r : S → Y) (hr : Function.Injective r) (f g : S → S) (h : ObservableCommute r f g) : Commute f g := by
  intro s; exact hr (h s)
theorem commute_symmetric (f g : S → S) (h : Commute f g) : Commute g f := by intro s; exact (h s).symm
theorem commuting_composition (f g h : S → S) (hf : Commute f h) (hg : Commute g h) : Commute (f ∘ g) h := by
  intro s; simp only [Function.comp_apply]; rw [hg s, hf (g s)]

end

end Knowledge.Foundations.InterventionCommutation
