import NERVA.Learning.Utility

/-! # Lokale Bestätigung und langsamere Nutzenspur -/

namespace Research.RecruitedConsolidation

open NERVA

/-- Konsolidierung erfordert vorhandene positive Nutzbarkeit, neue
positive Evidenz zu einer späteren Zeit und Erreichen der lokalen Schwelle. -/
def Confirms (previous : Option ℕ) (now : ℕ) (old sample updated gate : ℝ) : Prop :=
  ∃ earlier, previous = some earlier ∧ earlier < now ∧
    0 < old ∧ 0 < sample ∧ gate ≤ updated

/-- Auch eine starke erste Stichprobe genügt erst zusammen mit einer
späteren Bestätigung zur Konsolidierung. -/
theorem first_sample_unconfirmed (time : ℕ) (old sample updated gate : ℝ) :
    ¬ Confirms none time old sample updated gate := by
  simp [Confirms]

/-- Zwei lokale Hinweise im gleichen Zeitbatch ersetzen keine spätere
Bestätigung. -/
theorem same_timestamp_unconfirmed (time : ℕ) (old sample updated gate : ℝ) :
    ¬ Confirms (some time) time old sample updated gate := by
  simp [Confirms]

/-- Der Wechsel der Zeitkonstante am Zeitanker erhält den aktuellen
Nutzenswert. -/
theorem time_constant_change_at_anchor (u fast slow : ℝ) :
    utilityAtReal u 0 fast = utilityAtReal u 0 slow := by
  simp [utilityAtReal]

/-- Nach dem Wechsel ist die passive Nutzbarkeit bei nichtnegativem
Startwert zu jedem späteren Zeitpunkt mindestens so hoch wie bei der
schnellen Spur mit demselben Zeitanker. -/
theorem slower_decay_preserves_utility {u elapsed fast slow : ℝ}
    (hu : 0 ≤ u) (helapsed : 0 ≤ elapsed) (hfast : 0 < fast) (htau : fast ≤ slow) :
    utilityAtReal u elapsed fast ≤ utilityAtReal u elapsed slow := by
  have hdiv := div_le_div_of_nonneg_left helapsed hfast htau
  have hneg : -elapsed / fast ≤ -elapsed / slow := by
    simpa [neg_div] using neg_le_neg hdiv
  unfold utilityAtReal
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hu

/-- Eine beobachtete Nutzbarkeit oberhalb des Mindestwerts am gemeinsamen
Zeitanker übersteht die betrachtete Pause, wenn bereits der Mindestwert mit
langsamer Zeitkonstante an ihrem Ende die Pruning-Schwelle erreicht. -/
theorem passive_horizon_of_gate {start gate elapsed slow threshold : ℝ}
    (hstart : gate ≤ start) (hend : threshold ≤ utilityAtReal gate elapsed slow) :
    threshold ≤ utilityAtReal start elapsed slow := by
  unfold utilityAtReal at *
  exact hend.trans (mul_le_mul_of_nonneg_right hstart (Real.exp_pos _).le)

end Research.RecruitedConsolidation
