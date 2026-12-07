import Mathlib

/-!
# Limits of inferring internal properties from identical reports

Sources / inspiration: MATHLIB, AI-CONSCIOUSNESS, COGITATE.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Consciousness.InterfaceInvariance

variable {S R : Type*}
def ReportDetermines (report : S → R) (property : S → Prop) : Prop := ∃ decode : R → Prop, ∀ s, decode (report s) ↔ property s
theorem opposite_properties_block_report (r : S → R) (P : S → Prop) {a b : S} (he : r a=r b) (ha : P a) (hb : ¬ P b) : ¬ ReportDetermines r P := by
  rintro ⟨d,hd⟩; apply hb; apply (hd b).1; rw [← he]; exact (hd a).2 ha
theorem constant_property_reportable (r : S → R) (p : Prop) : ReportDetermines r (fun _ => p) := ⟨fun _ => p,by intro s; rfl⟩
theorem report_refinement {Q : Type*} (r : S → R) (r' : S → Q) (g : Q → R) (P : S → Prop) (h : ∀ s, g (r' s)=r s) (hd : ReportDetermines r P) : ReportDetermines r' P := by obtain ⟨d,hdec⟩ := hd; exact ⟨d ∘ g,by intro s; change d (g (r' s)) ↔ P s; rw [h]; exact hdec s⟩
def ExperienceReportabilityProblem (report : S → R) (experience : S → Prop) : Prop := ReportDetermines report experience

end Knowledge.Consciousness.InterfaceInvariance
