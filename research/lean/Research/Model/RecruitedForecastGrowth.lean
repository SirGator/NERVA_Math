import Research.Model.RecruitedForecastAdaptation

/-! # Zeitindex und Kontaktbudget für lokal bestätigte Formation -/

namespace Research.RecruitedForecastGrowth

open RecruitedForecastAdaptation

/-- Die Auswahl aus dem Zeitindex erfasst genau die Quellen, deren
verzögerter Impuls vor der Beobachtung und strikt im Bestätigungsfenster
liegt. Die Grenzen des berechneten Suchbereichs sind eingeschlossen. -/
theorem source_range_iff_confirmation
    {spike delay observation window : ℕ}
    (hdelay : delay < observation) (hwindow : 2 ≤ window) :
    (observation - delay - 1 - (window - 2) ≤ spike ∧
      spike ≤ observation - delay - 1) ↔
      Confirms (spike + delay) observation window := by
  unfold Confirms
  omega

variable {Source : Type*} [DecidableEq Source]

/-- Eine freie Stelle darf für eine neue Quelle belegt werden. Eine
bereits vorhandene Quelle zählt weiterhin als eine einzige Afferenz. -/
def addWithinQuota (quota : ℕ) (stored : Finset Source) (source : Source) : Finset Source :=
  if stored.card < quota then insert source stored else stored

theorem single_admission_preserves_quota {quota : ℕ}
    {stored : Finset Source} (source : Source) (h : stored.card ≤ quota) :
    (addWithinQuota quota stored source).card ≤ quota := by
  unfold addWithinQuota
  split
  · have card := Finset.card_insert_le (s := stored) (a := source)
    omega
  · exact h

/-- Unabhängig von Anzahl und Reihenfolge der beobachteten Quellen
bleibt jede Kombination aus Ziel und Verzögerung innerhalb ihrer Quote. -/
theorem repeated_admission_preserves_quota {quota : ℕ}
    {stored : Finset Source} (sources : List Source) (h : stored.card ≤ quota) :
    (sources.foldl (addWithinQuota quota) stored).card ≤ quota := by
  induction sources generalizing stored with
  | nil => exact h
  | cons source rest ih =>
    exact ih (single_admission_preserves_quota source h)

/-- Bei fester Zahl verfügbarer Verzögerungen und fester lokaler Quote
ist die Anzahl möglicher Kandidaten linear in der Zahl der Zielzellen. -/
theorem candidate_contact_budget {Target Delay : Type*}
    (targets : Finset Target) (delays : Finset Delay) (supports : Target → Delay → Finset Source)
    (quota : ℕ) (h : ∀ t ∈ targets, ∀ d ∈ delays, (supports t d).card ≤ quota) :
    (∑ t ∈ targets, ∑ d ∈ delays, (supports t d).card) ≤
      targets.card * (delays.card * quota) := by
  calc
    _ ≤ ∑ t ∈ targets, ∑ d ∈ delays, quota := by
      exact Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun d hd => h t ht d hd))
    _ = _ := by simp

/-- Auch ein vorab angelegter Kandidat mit Startgewicht null bleibt
bei ausschließlich unbestätigten Ankünften stumm. -/
theorem only_unconfirmed_keeps_zero (step : ℝ) (n : ℕ) :
    (remaining step)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [remaining]

end Research.RecruitedForecastGrowth
