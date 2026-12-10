import Research.Model.RecruitedSharedSlotCycle

/-! # Evidenz und Kapazität bei überlappenden Relaiszyklen -/

namespace Research.RecruitedRankedSlotCycle

open Research.RecruitedSharedSlotCycle

inductive ReturnSide where
  | left
  | right
  deriving DecidableEq

/-- Beide Rückwege sind bereit und konkurrieren um dieselbe einzelne
Freigabe. Ein noch offenes Folgefenster hält den Platz bis zum Abschluss. -/
def chooseReturn (openWindow : Bool) (left right : ℕ) : Option ReturnSide :=
  if openWindow then none
  else if right < left then some .left
  else if left < right then some .right
  else none

/-- Bei gleicher Bestätigungszahl wartet der gemeinsame Platz. -/
theorem equal_evidence_waits (count : ℕ) :
    chooseReturn false count count = none := by
  simp [chooseReturn]

/-- Eine bereits ausreichende Evidenz wird erst nach Abschluss
des überlappenden Fensters mit der anderen verglichen. -/
theorem open_window_waits (left right : ℕ) :
    chooseReturn true left right = none := by
  rfl

/-- Eine geschlossene, strikt stärkere Beobachtungsreihe entscheidet
den Konflikt in beiden Richtungen. -/
theorem strict_evidence_chooses (left right : ℕ) :
    (chooseReturn false left right = some .left ↔ right < left) ∧
    (chooseReturn false left right = some .right ↔ left < right) := by
  by_cases h : right < left
  · have h' : ¬left < right := by omega
    simp [chooseReturn, h, h']
  · by_cases h' : left < right <;> simp [chooseReturn, h, h']

/-- Die Auswahl betrifft nur die Ansprüche auf A. Anschließend prüft
die Kontraktion, ob die zugehörigen lokalen Freigaben erhalten bleiben. -/
def settle (trunk : Bool) (winner : Option ReturnSide) : Moves :=
  close ⟨trunk, true, true, winner == some .left, winner == some .right⟩

/-- Bei vorhandener gemeinsamer Freigabe bleiben nach der Kontraktion
genau der ausgewählte Dreierzyklus oder die leere Änderung übrig.
Jedes dieser Ergebnisse erfüllt die Kapazitätsgrenzen. -/
theorem settled_batches (winner : Option ReturnSide) :
    feasible (settle true winner) ∧
      settle true winner =
        match winner with
        | some .left => ⟨true, true, false, true, false⟩
        | some .right => ⟨true, false, true, false, true⟩
        | none => ⟨false, false, false, false, false⟩ := by
  cases winner with
  | none => exact ⟨by simp [feasible, settle, close, prune, Bool.toNat], rfl⟩
  | some side => cases side <;> exact ⟨by simp [feasible, settle, close, prune, Bool.toNat], rfl⟩

/-- Selbst strikter Vorrang kann die fehlende Platzfreigabe
an A nicht ersetzen. -/
theorem rank_cannot_replace_release (winner : Option ReturnSide) :
    settle false winner = ⟨false, false, false, false, false⟩ := by
  cases winner with
  | none => rfl
  | some side => cases side <;> rfl

end Research.RecruitedRankedSlotCycle
