import Research.Model.RecruitedLearnedRelay

/-! # Eindeutige Relaisbindung mit lokaler Bestätigung bei Wechseln -/

namespace Research.RecruitedExclusiveRelay

variable {Destination : Type*} [DecidableEq Destination]

/-- Zustand eines einzelnen Quell-Laufzeit-Paars. -/
structure Binding (Destination : Type*) where
  incumbent : Option Destination
  challenge : Option (Destination × ℕ)
  deriving DecidableEq

/-- Nur das abgeschlossene Beobachtungsfenster trägt Evidenz bei. -/
def closedWindow (threshold : ℕ) (state : Binding Destination) (votes : List Destination) :
    Binding Destination :=
  match votes.dedup with
  | [] => state
  | [target] =>
    if state.incumbent.isNone ∨ state.incumbent = some target then ⟨some target, none⟩
    else
      let previous := state.challenge.filter fun pending => decide (pending.1 = target)
      let count := (previous.map Prod.snd).getD 0 + 1
      if threshold ≤ count then ⟨some target, none⟩
      else {state with challenge := some (target, count)}
  | _ :: _ :: _ => {state with challenge := none}

/-- Ein leeres Fenster trägt weder eine Abwertung noch neue Evidenz bei. -/
theorem silence_preserves_binding (threshold : ℕ) (state : Binding Destination) :
    closedWindow threshold state [] = state := by
  simp [closedWindow]

/-- Mehrere unterschiedliche Zielbeobachtungen lassen den
Platz unverändert und löschen offene Umleitungsevidenz. -/
theorem competing_targets_cancel_challenge (threshold : ℕ) (state : Binding Destination)
    (votes : List Destination) (competition : 2 ≤ votes.dedup.length) :
    closedWindow threshold state votes = {state with challenge := none} := by
  unfold closedWindow
  split
  · simp_all
  · simp_all
  · rfl

/-- Eine Beobachtung des bisherigen Ziels erhält dessen Bindung,
auch wenn gleichzeitig eine andere Zielbeobachtung vorliegt. -/
theorem incumbent_observation_preserves_binding (threshold : ℕ) (state : Binding Destination)
    {target : Destination} (bound : state.incumbent = some target)
    (votes : List Destination) (observed : target ∈ votes) :
    closedWindow threshold state votes = {state with challenge := none} := by
  have contained : target ∈ votes.dedup := by simpa using observed
  unfold closedWindow
  split
  · simp_all
  · rename_i candidate equals
    rw [equals] at contained
    have same : target = candidate := by simpa using contained
    subst candidate
    simp [bound]
  · rfl

/-- Die letzte zulässige Ankunft gehört zum Fenster, eine Ankunft
am rechnerischen Fensterrand gehört bereits zum Folgezeitpunkt. -/
theorem confirmation_boundary {arrived observation window : ℤ} :
    (arrived < observation ∧ observation < arrived + window) ↔
      (arrived + 1 ≤ observation ∧ observation ≤ arrived + window - 1) := by
  omega

private abbrev Relay := Fin 2
private def initial : Binding Relay := ⟨some 0, none⟩
private def run (votes : List (List Relay)) : Binding Relay :=
  votes.foldl (closedWindow 3) initial

/-- Ein Ausreißer unmittelbar vor einer Beobachtung des bewährten
Ziels verkürzt die Bestätigung eines späteren Wechsels nicht. -/
theorem a_reaffirmed_incumbent_blocks_early_rebinding :
    (run [[1], [0, 1], [1], [1]]).incumbent = some 0 ∧
      (run [[1], [0, 1], [1], [1], [1]]).incumbent = some 1 := by
  decide

/-- Die gleiche Beobachtungsregel lässt den späteren Rückwechsel zu. -/
theorem three_unambiguous_windows_allow_round_trip :
    (run [[1], [1], [1]]).incumbent = some 1 ∧
      (run [[1], [1], [1], [0], [0], [0]]).incumbent = some 0 := by
  decide

end Research.RecruitedExclusiveRelay
