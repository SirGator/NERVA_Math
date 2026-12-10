module

public import Mathlib.Data.Finset.Card

public section

/-! # Lokale Gruppenformation unter verschachtelter Exposition

Die Zustände hier sind beobachtbare Quellmengen einer Zeile. Das Modell
abstrahiert von Gewichten, der geometrischen Kandidatensuche und dem
nächsten Spike. Ein Kapazitätsbeweis über Afferenzen liefert dadurch
eine strukturelle Voraussetzung für Erwerb.
-/

namespace Research.RecruitedInterleaving

variable {Source : Type*} [DecidableEq Source]

/-- Die Zeile erhält alle fehlenden Afferenzen, sofern das Budget reicht. -/
def close (cap : ℕ) (present active : Finset Source) : Finset Source :=
  if (present ∪ active).card ≤ cap then present ∪ active else present

/-- Die gemeinsame Formation ist vollständig oder lässt die Zeile unverändert. -/
theorem close_complete_or_unchanged
    (cap : ℕ) (present active : Finset Source) :
    active ⊆ close cap present active ∨ close cap present active = present := by
  by_cases h : (present ∪ active).card ≤ cap
  · exact Or.inl (by simp [close, h])
  · exact Or.inr (by simp [close, h])

/-- Die gemeinsame Formation überschreitet keinen zulässigen Eingangsgrad. -/
theorem close_card_le {cap : ℕ} {present active : Finset Source}
    (hcap : present.card ≤ cap) : (close cap present active).card ≤ cap := by
  by_cases h : (present ∪ active).card ≤ cap <;> simp [close, h, hcap]

/-- Eine freie oder kompatibel reservierte Zeile enthält nach bezahlbarer
Formation genau die beobachtete Quellmenge. -/
theorem close_reserved {cap : ℕ} {present active : Finset Source}
    (hcompatible : present ⊆ active) (hcap : active.card ≤ cap) :
    close cap present active = active := by
  have hunion : present ∪ active = active := Finset.union_eq_right.mpr hcompatible
  simp [close, hunion, hcap]

omit [DecidableEq Source] in
/-- Eine noch ungebildete Zeile mit einer Afferenz aus einem disjunkten
früheren Reiz ist für den aktuellen Reiz keine kompatible Reservierung. -/
theorem disjoint_reservation_unavailable {present active : Finset Source}
    (hprevious : present.Nonempty) (hdisjoint : Disjoint present active) :
    ¬ present ⊆ active := by
  obtain ⟨source, hsource⟩ := hprevious
  intro hcompatible
  exact (Finset.disjoint_left.mp hdisjoint) hsource (hcompatible hsource)

/-- Vier einzelne Afferenzen aus vier disjunkten Zweiergruppen können
den Eingangsgrad auslasten, während jede der vier Gruppen unvollständig bleibt. -/
theorem single_edge_fragmentation :
    ({0, 2, 4, 6} : Finset ℕ).card = 4 ∧
      ∀ p : Fin 4, ¬ ({2 * p.val, 2 * p.val + 1} : Finset ℕ) ⊆ {0, 2, 4, 6} := by
  decide

/-- Wird die Probezeit frühestens bei der Bildung gestartet, kann ein
Pruning-Schritt mit durchgehend unzureichendem Nutzen eine provisorische
Afferenz vor dem nächsten Besuch im selben Zyklus noch nicht entfernen,
sofern die Probezeit länger als der Besuchsabstand ist. -/
theorem probation_spans_revisit {created belowSince revisit hold : ℕ}
    (hstart : created ≤ belowSince) (hhold : revisit - created < hold) :
    revisit - belowSince < hold :=
  (Nat.sub_le_sub_left hstart _).trans_lt hhold

end Research.RecruitedInterleaving
