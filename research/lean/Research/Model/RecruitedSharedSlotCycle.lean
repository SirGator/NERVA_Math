import Research.Model.RecruitedRelayExchange

/-! # Überlappende Relaiszyklen mit einer gemeinsamen Freigabe -/

namespace Research.RecruitedSharedSlotCycle

open Research.RecruitedRelayExchange

/-- Zwei Äste teilen sich die Leitung von A nach B. Der linke Ast
läuft B → C → A, der rechte B → D → A. -/
structure Moves where
  trunk : Bool
  toLeft : Bool
  toRight : Bool
  leftReturn : Bool
  rightReturn : Bool
  deriving DecidableEq

private def blocked : Moves := ⟨false, false, false, false, false⟩
private def leftCycle : Moves := ⟨true, true, false, true, false⟩
private def rightCycle : Moves := ⟨true, false, true, false, true⟩

/-- Alle vier Zielplätze sind mit je zwei Kontakten belegt.
Am Platz A gibt nur die gemeinsame Leitung einen Kontakt frei. -/
def feasible (moves : Moves) : Prop :=
  moves.leftReturn.toNat + moves.rightReturn.toNat ≤ moves.trunk.toNat ∧
  moves.trunk.toNat ≤ moves.toLeft.toNat + moves.toRight.toNat ∧
  moves.toLeft.toNat ≤ moves.leftReturn.toNat ∧
  moves.toRight.toNat ≤ moves.rightReturn.toNat

/-- Bei voller Belegung zwei passt eine Gruppe genau dann,
wenn ihre Zugänge durch tatsächliche Abgänge gedeckt sind. -/
theorem full_slot_fits_iff {incoming departing : ℕ} (limit : departing ≤ 2) :
    fits 2 ⟨2, departing, incoming⟩ ↔ incoming ≤ departing := by
  change incoming ≤ 2 - (2 - departing) ↔ incoming ≤ departing
  omega

/-- Die einzigen zulässigen Teilmengen im Modell sind der linke
Zyklus, der rechte Zyklus und die leere Änderung. -/
theorem feasible_batches (moves : Moves) :
    feasible moves ↔ moves = leftCycle ∨ moves = rightCycle ∨ moves = blocked := by
  rcases moves with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    simp [feasible, leftCycle, rightCycle, blocked, Bool.toNat]

/-- Eine gleichzeitige Runde streicht alle Eingänge eines Ziels,
wenn der aktuelle Satz von Abgängen dort nicht ausreicht. -/
def prune (moves : Moves) : Moves :=
  let roomA := decide (moves.leftReturn.toNat + moves.rightReturn.toNat ≤ moves.trunk.toNat)
  let roomB := decide (moves.trunk.toNat ≤ moves.toLeft.toNat + moves.toRight.toNat)
  let roomC := decide (moves.toLeft.toNat ≤ moves.leftReturn.toNat)
  let roomD := decide (moves.toRight.toNat ≤ moves.rightReturn.toNat)
  ⟨moves.trunk && roomB, moves.toLeft && roomC, moves.toRight && roomD,
    moves.leftReturn && roomA, moves.rightReturn && roomA⟩

/-- Höchstens fünf Streichungen sind in diesem Fall möglich. -/
def close (moves : Moves) : Moves := (prune^[5]) moves

/-- Sobald beide Äste dieselbe Freigabe beanspruchen, fallen
die zugesagten Abgänge bis zur gemeinsamen Leitung weg. -/
theorem overlapping_cycles_block_without_priority :
    close ⟨true, true, true, true, true⟩ = blocked := by
  rfl

/-- Fehlt die gemeinsame Abfahrt, kann keiner der vorbereiteten
Äste einen neuen Kontakt am gemeinsamen Ziel erhalten. -/
theorem no_cycle_without_shared_release :
    close ⟨false, true, true, true, true⟩ = blocked := by
  rfl

/-- Eine widerrufene Rückverbindung reicht aus, um den anderen
Zyklus zu schließen. Ihr eigener vorgelagerter Ast fällt weg. -/
theorem one_revocation_unblocks_the_other :
    close ⟨true, true, true, false, true⟩ = rightCycle ∧
    close ⟨true, true, true, true, false⟩ = leftCycle := by
  exact ⟨rfl, rfl⟩

end Research.RecruitedSharedSlotCycle
