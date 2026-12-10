import Research.Model.RecruitedRelayFeedback
import Mathlib.Analysis.Complex.Exponential

/-! # Rückkopplung mit einer Spur des Präfixes statt eines separaten Taktspikes -/

namespace Research.RecruitedPrefixFeedback

/-- Subthreshold voltage left by the precursor after a time measured in microseconds. -/
noncomputable def prefixTrace (elapsed : ℝ) : ℝ :=
  (65 / 100) * Real.exp (-elapsed / 20000)

/-- Jeder der einzelnen Beiträge bleibt unter der Markerschwelle. -/
theorem individual_contributions_below_threshold {elapsed : ℝ} (age : 0 ≤ elapsed) :
    prefixTrace elapsed < 1 ∧ (60 / 100 : ℝ) < 1 := by
  have decay : Real.exp (-elapsed / 20000) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  unfold prefixTrace
  constructor <;> linarith

/-- Die Präfixspur und der Nachbarspike genügen am Marker im gesamten
untersuchten Zeitbereich, auch in der verspäteten Kontrolle. -/
theorem trace_and_feedback_reach_threshold {elapsed : ℝ} (latest : elapsed ≤ 6945) :
    1 ≤ prefixTrace elapsed + 60 / 100 := by
  have residual := Real.add_one_le_exp (-elapsed / 20000)
  unfold prefixTrace
  linarith

/-- Bei gleicher Laufzeit der beiden Wege hängt die relative
Beobachtungszeit allein vom Präfixabstand und den lokalen Afferenzen ab. -/
theorem common_delay_cancels {recipient sender delay bridge observation : ℤ} :
    (sender + delay + bridge + observation) - (recipient + delay) =
      sender - recipient + bridge + observation := by
  omega

/-- Die rohe Präfixfolge mit 255 µs Abstand lässt bei ±25 µs Versatz
die Beobachtung strikt nach der Ankunft und vor dem Fensterrand liegen. -/
theorem jitter_grid_confirmed {arrival jitter : ℤ}
    (lower : -25 ≤ jitter) (upper : jitter ≤ 25) :
    arrival < arrival + 70 + jitter ∧ arrival + 70 + jitter < arrival + 150 := by
  omega

/-- Die um 200 µs verspätete Beobachtung kommt weder in das
passende Fenster noch in das eines anderen Rasterpunkts mit
mindestens 1300 µs Abstand zur passenden Laufzeit. -/
theorem delayed_bridge_misses_delay_grid {delay candidate jitter : ℤ}
    (lower : -25 ≤ jitter) (upper : jitter ≤ 25)
    (separated : candidate ≤ delay ∨ delay + 1300 ≤ candidate) :
    ¬ (candidate < delay + 270 + jitter ∧ delay + 270 + jitter < candidate + 150) := by
  omega

end Research.RecruitedPrefixFeedback
