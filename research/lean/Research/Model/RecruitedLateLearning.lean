import Reference.InformationTheory.FiniteReadout

/-! # Historische Ausgangsbelegung bei späterem Erwerb -/

namespace Research.RecruitedLateLearning

open Reference.FiniteReadout

variable {Old New Channel : Type*}

/-- Eindeutige alte und neue Antworten ergeben eine eindeutige gemeinsame
Zuordnung, wenn die neue Phase keinen früher vergebenen Ausgang nutzt. -/
theorem selective_of_disjoint_phases
    (old : Old → Option Channel) (new : New → Option Channel)
    (hOld : Selective old) (hNew : Selective new)
    (hFresh : ∀ a b, old a ≠ new b) :
    Selective (Sum.elim old new) := by
  constructor
  · intro cue
    cases cue with
    | inl a => exact hOld.1 a
    | inr b => exact hNew.1 b
  · intro x y heq
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (hOld.2 heq)
      | inr b => exact (hFresh a b heq).elim
    | inr a =>
      cases y with
      | inl b => exact (hFresh b a heq.symm).elim
      | inr b => exact congrArg Sum.inr (hNew.2 heq)

/-- Auch bei zwischenzeitlichem Vergessen begrenzt die Ausgangszahl den
späteren Erwerb, wenn frühere Ausgänge für neue Reize ausgeschlossen sind. -/
theorem historical_output_budget [Fintype Old] [Fintype New] [Fintype Channel]
    (old : Old → Option Channel) (new : New → Option Channel)
    (hOld : Selective old) (hNew : Selective new)
    (hFresh : ∀ a b, old a ≠ new b) :
    Fintype.card Old + Fintype.card New ≤ Fintype.card Channel :=
  old_and_new_count_le_output_count (Sum.elim old new)
    (selective_of_disjoint_phases old new hOld hNew hFresh)

end Research.RecruitedLateLearning
