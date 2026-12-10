import Research.Model.RecruitedContextualCover

/-! # Weiterlernen und vollständige Abdeckung im gemeinsamen Zeitfenster -/

namespace Research.RecruitedContinualCover

open RecruitedUniqueCover (chooseForced)
open RecruitedContextualCover (PayloadSource PrefixSource QualifiedCue bindSources)

/-- Abstrakte Bestätigung einer vollständigen neuen Stütze in freier Kapazität.
Der beobachtete Reiz ist die Quellmenge des abgeschlossenen Fensters. -/
def confirmAtom {Source : Type*} [DecidableEq Source] (size capacity : ℕ)
    (stored : List (Finset Source)) (observed : Finset Source) : List (Finset Source) :=
  if observed.card = size ∧ stored.length < capacity ∧ observed ∉ stored
  then stored ++ [observed]
  else stored

variable {Source : Type*} [DecidableEq Source]

/-- Breitere Reize können aus vorhandenen Stützen gelesen werden und
verbrauchen keinen weiteren Platz für einzeln gelernte Stützen. -/
theorem wide_volley_does_not_reserve_slot {size capacity : ℕ}
    (stored : List (Finset Source)) {closed : Finset Source} (wide : size < closed.card) :
    confirmAtom size capacity stored closed = stored := by
  simp [confirmAtom, ne_of_gt wide]

/-- Eine einzelne zusätzliche Quelle am Fensterrand kann verhindern, dass
der vorläufige Teilreiz fälschlich als neue Erfahrung belegt wird. -/
theorem late_source_prevents_premature_reservation {size capacity : ℕ}
    {stored : List (Finset Source)} {provisional : Finset Source} {late : Source}
    (exactSize : provisional.card = size) (available : stored.length < capacity)
    (unlearned : provisional ∉ stored) (distinct : late ∉ provisional) :
    confirmAtom size capacity stored provisional = stored ++ [provisional] ∧
      confirmAtom size capacity stored (insert late provisional) = stored := by
  refine ⟨by simp [confirmAtom, exactSize, available, unlearned], ?_⟩
  apply wide_volley_does_not_reserve_slot
  rw [Finset.card_insert_of_notMem distinct, exactSize]
  exact Nat.lt_succ_self _

/-- Bestätigung fügt genau eine Stütze am Ende an oder bewahrt den Zustand. -/
theorem confirmation_preserves_old_supports (size capacity : ℕ)
    (stored : List (Finset Source)) (closed : Finset Source) :
    stored <+: confirmAtom size capacity stored closed := by
  unfold confirmAtom
  split
  · exact ⟨[closed], rfl⟩
  · exact ⟨[], by simp⟩

/-- Eine zusätzliche Stütze, deren Quellen im alten Reiz fehlen, kann
dessen vollständige Abdeckung nicht ändern. -/
theorem unrelated_support_preserves_selection (seen : Finset Source)
    (stored : List (Finset Source)) (fresh : Finset Source) (absent : ¬ fresh ⊆ seen) :
    chooseForced seen (stored ++ [fresh]) = chooseForced seen stored := by
  simp [chooseForced, absent]

private def qualified (pair : Finset PayloadSource) (context : PrefixSource) :
    QualifiedCue := bindSources pair {context}

private def aLeft : QualifiedCue := qualified {0, 1} 0
private def aRight : QualifiedCue := qualified {1, 2} 0
private def bLeft : QualifiedCue := qualified {1, 2} 1
private def bRight : QualifiedCue := qualified {0, 2} 1
private def full (context : PrefixSource) : QualifiedCue :=
  bindSources (Finset.univ : Finset PayloadSource) {context}

private def initial : List QualifiedCue := [aLeft, aRight, bLeft]

private def live : List QualifiedCue :=
  confirmAtom 3 4 (confirmAtom 3 4 initial (full 0)) bRight

/-- Dasselbe lokale Speicherverfahren erhält A im laufenden Betrieb,
lernt die fehlende B-Stütze und gibt danach auch für B beide Teile aus. -/
theorem live_context_acquisition_and_preservation :
    chooseForced (full 0) initial = [aLeft, aRight] ∧
    chooseForced (full 1) initial = [] ∧
    live = [aLeft, aRight, bLeft, bRight] ∧
    chooseForced (full 0) live = [aLeft, aRight] ∧
    chooseForced (full 1) live = [bLeft, bRight] := by
  decide

end Research.RecruitedContinualCover
