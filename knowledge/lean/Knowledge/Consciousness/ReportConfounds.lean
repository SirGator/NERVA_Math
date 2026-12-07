import Mathlib

/-!
# Behavioral report does not identify internal mechanisms

Sources / inspiration: MATHLIB, AI-CONSCIOUSNESS, COGITATE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Consciousness.ReportConfounds

variable {M R : Type*}
def ReportIdentifies (report : M → R) (indicator : M → Prop) : Prop := ∀ m n, report m = report n → (indicator m ↔ indicator n)
theorem identical_report_distinct_indicator (report : M → R) (indicator : M → Prop) (m n : M) (hr : report m = report n) (hm : indicator m) (hn : ¬ indicator n) : ¬ ReportIdentifies report indicator := fun h => hn ((h m n hr).mp hm)
theorem injective_report_identifies (report : M → R) (indicator : M → Prop) (h : Function.Injective report) : ReportIdentifies report indicator := by intro m n hr; rw [h hr]
def ReportIndependentTestTarget (report : M → R) (indicator : M → Prop) : Prop := ∃ m n, report m = report n ∧ indicator m ∧ ¬ indicator n

end Knowledge.Consciousness.ReportConfounds
