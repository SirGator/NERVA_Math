import Research.Model.RecruitedRelayCycle

/-! # Messbare Rückkopplung zwischen lokal lernenden Relaisdomänen -/

namespace Research.RecruitedRelayFeedback

/-- Zwei am selben Zeitpunkt ankommende Beiträge wirken am lokalen Marker. -/
def markerFires (threshold feedback gate : ℝ) (remote gated : Bool) : Prop :=
  threshold ≤ (if remote then feedback else 0) + (if gated then gate else 0)

/-- Sind beide Beiträge einzeln unterschwellig und zusammen hinreichend,
benötigt der Spike die Ankunft vom Nachbarn und den lokalen Takt. -/
theorem marker_iff_coincidence {threshold feedback gate : ℝ}
    (positive : 0 < threshold) (remoteWeak : feedback < threshold)
    (localWeak : gate < threshold) (combined : threshold ≤ feedback + gate)
    (remote gated : Bool) :
    markerFires threshold feedback gate remote gated ↔ remote = true ∧ gated = true := by
  cases remote <;> cases gated <;>
    simp [markerFires, not_le_of_gt positive, not_le_of_gt remoteWeak,
      not_le_of_gt localWeak, combined]

/-- Der Marker liefert Evidenz, wenn seine nachgelagerte Beobachtung
nach der Kandidatenankunft und vor dem Fensterrand liegt. -/
theorem marker_arrival_confirmed {arrival offset observationDelay window : ℤ}
    (afterArrival : 0 < offset + observationDelay)
    (beforeClose : offset + observationDelay < window) :
    arrival < arrival + offset + observationDelay ∧
      arrival + offset + observationDelay < arrival + window := by
  omega

/-- Eine späte Beobachtung am Fensterrand ist ausgeschlossen. -/
theorem delayed_observation_beyond_window {arrival offset observationDelay window : ℤ}
    (late : window ≤ offset + observationDelay) :
    ¬ (arrival < arrival + offset + observationDelay ∧
      arrival + offset + observationDelay < arrival + window) := by
  omega

variable {Slot : Type*}

/-- Projektion einer gesättigten Lernphase auf ihre Bindung, nachdem
die vollständige Permutation lokal bestätigt und zugelassen wurde. -/
def transfer (enabled : Bool) (existing sender input : Equiv.Perm Slot) : Equiv.Perm Slot :=
  if enabled then input.trans sender else existing

/-- Mit erhaltenem Nachbarsignal hängt der neue Zielplatz vom bereits
gelernten Ausgang des Senders bei derselben externen Eingabe ab. -/
theorem sender_change_changes_proposal {receiver senderA senderB input : Equiv.Perm Slot}
    {source : Slot} (changed : senderA (input source) ≠ senderB (input source)) :
    transfer true receiver senderA input source ≠ transfer true receiver senderB input source := by
  simpa [transfer] using changed

/-- Der Rückweg wird mit derselben Reihenfolge der Präfixe angeregt. -/
def roundTrip (forward returned : Bool) (rotation : Equiv.Perm Slot) :
    Equiv.Perm Slot × Equiv.Perm Slot :=
  let downstream := transfer forward (Equiv.refl Slot) (Equiv.refl Slot) rotation
  let upstream := transfer returned (Equiv.refl Slot) downstream (Equiv.refl Slot)
  (upstream, downstream)

/-- In der abstrahierten Versuchsanordnung bestimmt die jeweilige
Richtung, bis zu welcher Domäne sich die Rotation fortsetzt. -/
theorem paired_ablation_separates_directions (rotation : Equiv.Perm Slot) :
    roundTrip true true rotation = (rotation, rotation) ∧
      roundTrip false true rotation = (Equiv.refl Slot, Equiv.refl Slot) ∧
      roundTrip true false rotation = (Equiv.refl Slot, rotation) := by
  simp [roundTrip, transfer]

end Research.RecruitedRelayFeedback
