import Research.Model.RecruitedExclusiveRelay

/-! # Kapazität bei gemeinsamer Umleitung gelernter Relaisbindungen -/

namespace Research.RecruitedRelayExchange

/-- Gezählt werden unterschiedliche Quellen am selben Ziel mit derselben Laufzeit. -/
structure SlotUpdate where
  occupied : ℕ
  departing : ℕ
  arriving : ℕ

/-- Gemeinsame Buchung nach Abzug der tatsächlich freien Plätze. -/
def occupancy (update : SlotUpdate) : ℕ :=
  update.occupied - update.departing + update.arriving

/-- Ein Ziel akzeptiert die Gruppe nur bei ausreichender Kapazität. -/
def fits (capacity : ℕ) (update : SlotUpdate) : Prop :=
  update.arriving ≤ capacity - (update.occupied - update.departing)

/-- Für einen gültigen Anfangsbestand ist die Zulassungsbedingung
äquivalent zur Erhaltung des Kontaktbudgets. -/
theorem fits_iff_capacity {capacity : ℕ} (update : SlotUpdate)
    (initial : update.occupied ≤ capacity) :
    fits capacity update ↔ occupancy update ≤ capacity := by
  unfold fits occupancy
  omega

/-- An einem voll belegten Ziel setzt jede Ankunft eine Abfahrt voraus. -/
theorem saturated_requires_departure {capacity : ℕ} (update : SlotUpdate)
    (full : update.occupied = capacity) (releases : update.departing ≤ update.occupied)
    (allowed : fits capacity update) :
    update.arriving ≤ update.departing := by
  unfold fits at allowed
  omega

/-- Bei gleicher Zahl an Ab- und Zugängen bleibt die Belegung
an jedem Platz eines geschlossenen Tauschs genau erhalten. -/
theorem balanced_exchange_preserves_occupancy {Slot : Type*} (updates : Slot → SlotUpdate)
    (valid : ∀ slot, (updates slot).departing ≤ (updates slot).occupied)
    (balanced : ∀ slot, (updates slot).departing = (updates slot).arriving) :
    ∀ slot, occupancy (updates slot) = (updates slot).occupied := by
  intro slot
  unfold occupancy
  rw [← balanced slot, Nat.sub_add_cancel (valid slot)]

/-- Bei Budget eins passt der wechselseitige Tausch, sobald beide
Quell-Laufzeit-Paare eine bestätigte Abfahrt anbieten. -/
theorem full_pair_requires_both_moves (moveA moveB : Bool) :
    (fits 1 ⟨1, moveA.toNat, moveB.toNat⟩ ∧
        fits 1 ⟨1, moveB.toNat, moveA.toNat⟩) ↔ moveA = moveB := by
  cases moveA <;> cases moveB <;> simp [fits, Bool.toNat]

/-- Wird am Ende einer vollen Kette kein Platz freigegeben, kann auch
das vorausgehende Relais keine Freigabe für eine weitere Ankunft verbuchen. -/
theorem blocked_tail_propagates {incoming relayMove : ℕ}
    (tail : fits 1 ⟨1, 0, relayMove⟩) (preceding : fits 1 ⟨1, relayMove, incoming⟩) :
    relayMove = 0 ∧ incoming = 0 := by
  simp [fits] at tail
  subst relayMove
  simp [fits] at preceding
  simp [preceding]

end Research.RecruitedRelayExchange
