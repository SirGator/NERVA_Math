import Research.Model.RecruitedExclusiveRelay

/-! # Gewichtserhalt unter widersprüchlicher Beobachtung -/

namespace Research.RecruitedAmbiguousFeedback

open Research.RecruitedExclusiveRelay

variable {Target : Type*} [DecidableEq Target]

/-- Vollendeter Gewichtsschritt am bisherigen Ziel. Die Schonung setzt
widersprüchliche Beobachtungen voraus, aus denen das alte Ziel fehlt. -/
def establishedStep (protect : Bool) (incumbent : Target) (ceiling gain loss weight : ℝ)
    (votes : List Target) : ℝ :=
  if incumbent ∈ votes then min ceiling (weight + gain)
  else if protect = true ∧ 2 ≤ votes.dedup.length then weight
  else max 0 (weight - loss)

/-- Eine bestätigte Alternative allein oder ein leeres Fenster lösen
die bisherige Abwertung aus. Hier wird der leere Fall isoliert. -/
theorem silence_still_depresses (protect : Bool) (incumbent : Target)
    (ceiling gain loss weight : ℝ) :
    establishedStep protect incumbent ceiling gain loss weight [] = max 0 (weight - loss) := by
  simp [establishedStep]

/-- Eine wirkliche Beobachtung des alten Ziels behält ihren Gewichtszuwachs. -/
theorem direct_confirmation_still_potentiates (protect : Bool) (incumbent : Target)
    (ceiling gain loss weight : ℝ) {votes : List Target} (observed : incumbent ∈ votes) :
    establishedStep protect incumbent ceiling gain loss weight votes = min ceiling (weight + gain) := by
  simp [establishedStep, observed]

/-- Ohne Schutz führt eine ausgebliebene Beobachtung des alten Ziels
auch bei konkurrierenden Nachbarn zu einem Gewichtsverlust. -/
theorem legacy_loses_weight_without_incumbent (incumbent : Target) (ceiling gain loss weight : ℝ)
    {votes : List Target} (absent : incumbent ∉ votes) (positive : 0 < weight) (decay : 0 < loss) :
    establishedStep false incumbent ceiling gain loss weight votes < weight := by
  simpa [establishedStep, absent] using
    (max_lt positive (sub_lt_self weight decay) : max 0 (weight - loss) < weight)

/-- Jede endliche Folge widersprüchlicher Fenster erhält das
Gewicht des unbeobachteten Altpfads mit aktivem Schutz exakt. -/
theorem repeated_ambiguity_preserves_weight (incumbent : Target) (ceiling gain loss weight : ℝ)
    (windows : List (List Target))
    (ambiguous : ∀ votes ∈ windows, incumbent ∉ votes ∧ 2 ≤ votes.dedup.length) :
    windows.foldl (establishedStep true incumbent ceiling gain loss) weight = weight := by
  induction windows with
  | nil => rfl
  | cons votes rest ih =>
    have here := ambiguous votes (by simp)
    simp only [List.foldl_cons]
    rw [show establishedStep true incumbent ceiling gain loss weight votes = weight by
      simp [establishedStep, here.1, here.2]]
    exact ih fun later h => ambiguous later (by simp [h])

private abbrev Relay := Fin 3
private def challenged : Binding Relay := ⟨some 0, some (1, 2)⟩

/-- Zwei Alternativen löschen die alte Wechselspur. In diesem
dreizieligen Beispiel braucht der Wechsel danach erneut drei Stimmen. -/
theorem conflict_requires_fresh_unambiguous_windows :
    let cleared := closedWindow 3 challenged [1, 2]
    (([[1], [1]] : List (List Relay)).foldl (closedWindow 3) cleared).incumbent = some 0 ∧
      (([[1], [1], [1]] : List (List Relay)).foldl (closedWindow 3) cleared).incumbent = some 1 := by
  dsimp only
  have distinct : 2 ≤ ([1, 2] : List Relay).dedup.length := by decide
  rw [competing_targets_cancel_challenge 3 challenged [1, 2] distinct]
  decide

end Research.RecruitedAmbiguousFeedback
