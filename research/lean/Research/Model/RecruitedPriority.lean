module

public import Mathlib.Data.Nat.Basic

public section

/-! # Lokaler Vorrang nach beobachteter Evidenz und Alter der Stützkanten

Die Ergebnisse vergleichen bereits akzeptierte Kandidaten nach dem
lokalen Abgleich. Ankunftsfenster, Plastizität und Refraktärität
bestimmen, welche Kandidaten in den Vergleich gelangen.
-/

namespace Research.RecruitedPriority

/-- Anzahl sichtbarer positiver Quellen, Beginn ihrer zusammenhängenden
positiven Stütze und feste Priorität innerhalb eines lateralen Pools. -/
structure Evidence where
  sources : ℕ
  since : ℕ
  rank : ℕ

/-- Mehr Quellen haben Vorrang. Bei gleicher Evidenz entscheidet der
frühere Beginn, bei gleichem Beginn die feste Priorität. -/
def Preferred (a b : Evidence) : Prop :=
  b.sources < a.sources ∨
    a.sources = b.sources ∧
      (a.since < b.since ∨ a.since = b.since ∧ b.rank < a.rank)

/-- Ein von mehr aktiven Quellen gestützter Kandidat gewinnt den Vergleich
auch dann, wenn sein positiver Pfad erst später entstanden ist. -/
theorem stronger_evidence_preferred {a b : Evidence} (h : b.sources < a.sources) :
    Preferred a b :=
  Or.inl h

/-- Bei gleich vielen beobachteten Stützquellen wahrt früherer Erwerb den
Vorrang gegen eine später gebildete Repräsentation mit beliebigem Rang. -/
theorem earlier_support_preferred {old new : Evidence}
    (heq : old.sources = new.sources) (hprior : old.since < new.since) :
    Preferred old new ∧ ¬ Preferred new old := by
  constructor
  · exact Or.inr ⟨heq, Or.inl hprior⟩
  · intro reverse
    unfold Preferred at reverse
    omega

/-- Ein akzeptierter Pfad mit mindestens ebenso vielen Quellen und
früherer Stütze als jeder andere akzeptierte Kandidat hat Vorrang im
gesamten Pool. -/
theorem established_path_wins {Cell : Type} (evidence : Cell → Evidence) (old : Cell)
    (h : ∀ rival, rival ≠ old →
      (evidence rival).sources ≤ (evidence old).sources ∧
      (evidence old).since < (evidence rival).since) :
    ∀ rival, rival ≠ old → Preferred (evidence old) (evidence rival) := by
  intro rival hne
  obtain ⟨hsources, hprior⟩ := h rival hne
  rcases Nat.lt_or_eq_of_le hsources with hlt | heq
  · exact stronger_evidence_preferred hlt
  · exact (earlier_support_preferred heq.symm hprior).1

/-- Eine deterministische Einzelantwort auf einen geteilten Hinweis
schließt die gleichzeitige Zuordnung zu zwei verschiedenen Klassen aus. -/
theorem shared_cue_cannot_select_two_classes {Cue Output : Type}
    (response : Cue → Option Output) (shared : Cue) {left right : Output}
    (hne : left ≠ right) :
    ¬ (response shared = some left ∧ response shared = some right) := by
  rintro ⟨hl, hr⟩
  exact hne (Option.some.inj (hl.symm.trans hr))

end Research.RecruitedPriority
