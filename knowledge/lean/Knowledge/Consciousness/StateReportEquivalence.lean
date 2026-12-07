import Mathlib

/-!
# Limitations of a finite report interface

Sources / inspiration: MATHLIB, AI-CONSCIOUSNESS, COGITATE.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Consciousness.StateReportEquivalence

def ReportEquivalent (report : S → R) (a b : S) : Prop := report a = report b
def Determines (report : S → R) (property : S → Prop) : Prop := ∀ a b, ReportEquivalent report a b → (property a ↔ property b)
theorem report_collision_refutes (r : S → R) (p : S → Prop) (a b : S) (he : r a = r b) (ha : p a) (hb : ¬ p b) : ¬ Determines r p := by intro h; exact hb ((h a b he).mp ha)
theorem injective_determines (r : S → R) (p : S → Prop) (h : Function.Injective r) : Determines r p := by intro a b he; have hab := h he; subst b; rfl
def InterventionSensitiveTarget (r : S → R) (test : S → I → O) : Prop := ∀ a b, a ≠ b → r a = r b → ∃ i, test a i ≠ test b i

end Knowledge.Consciousness.StateReportEquivalence
