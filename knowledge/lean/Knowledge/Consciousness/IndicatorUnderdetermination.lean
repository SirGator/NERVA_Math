import Mathlib

/-!
# Non-identification of latent properties by observational indicators

Sources / inspiration: MATHLIB, AI-CONSCIOUSNESS.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Consciousness.IndicatorUnderdetermination

noncomputable section

def Identifies (indicator : S → I) (property : S → Prop) : Prop := ∀ a b,indicator a=indicator b→(property a↔property b)
theorem collision_refutes_identification (indicator : S → I) (property : S → Prop) (a b : S) (h : indicator a=indicator b) (ha : property a) (hb : ¬property b) : ¬Identifies indicator property := by
  intro hi; exact hb ((hi a b h).mp ha)
theorem constant_indicator_limitation (property : S → Prop) (a b : S) (ha : property a) (hb : ¬property b) : ¬Identifies (fun _ : S => ()) property := collision_refutes_identification _ _ a b rfl ha hb
def PhenomenalIndicatorHypothesis (indicator : S → I) (experience : S → Prop) : Prop := Identifies indicator experience

end

end Knowledge.Consciousness.IndicatorUnderdetermination
