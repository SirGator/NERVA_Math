import Mathlib

/-! # Zeitfenster einer nativen Vorhersageafferenz

Der vorangehende Reiz löst nach `motorLatency` einen Ausgangsspike aus.
Seine verzögerte Afferenz erreicht die Vorhersagezelle nach `delay`
weiteren Zeitschritten. Der nächste Reiz kommt nach `interval`.
Sein lokales Ausgangsgegenstück erreicht dieselbe Vorhersagezelle nach
`motorLatency + anchorDelay` weiteren Zeitschritten.
-/

namespace Research.RecruitedForecast

/-- Die Afferenz erreicht die Vorhersagezelle vor dem nächsten Reiz.
Beim Eintreffen des lokalen Gegenstücks ist ihr Abstand kleiner als
das exklusive Ende des STDP-Fensters. -/
def UsableDelay (motorLatency anchorDelay interval window delay : ℕ) : Prop :=
  0 < delay ∧ motorLatency + delay < interval ∧ interval + anchorDelay < delay + window

/-- Bei gleicher Motorlatenz liegt der vorangehende lokale Eingang vor
der nächsten Beobachtung und strikt innerhalb des STDP-Fensters
ihres lokalen Gegenstücks. -/
theorem arrival_precedes_observation_and_pairs
    {motorLatency anchorDelay interval window delay : ℕ}
    (h : UsableDelay motorLatency anchorDelay interval window delay) :
    motorLatency + delay < interval ∧
      motorLatency + delay < interval + motorLatency + anchorDelay ∧
      interval + motorLatency + anchorDelay - (motorLatency + delay) < window := by
  obtain ⟨_, hearly, hwindow⟩ := h
  omega

/-- Die kleinste mögliche positive Vorlaufzeit beträgt einen Zeitschritt.
Die Motorlatenz und die Verzögerung des lokalen Gegenstücks müssen
deshalb mit diesem zusätzlichen Schritt ins Lernfenster passen. -/
theorem usable_delay_exists_iff {motorLatency anchorDelay interval window : ℕ} :
    (∃ delay, UsableDelay motorLatency anchorDelay interval window delay) ↔
      motorLatency + 1 < interval ∧ motorLatency + anchorDelay + 1 < window := by
  unfold UsableDelay
  constructor
  · rintro ⟨delay, hdelay, hearly, hwindow⟩
    omega
  · rintro ⟨hlatency, hwindow⟩
    exact ⟨interval - (motorLatency + 1), by omega, by omega, by omega⟩

/-- Konkrete Zeiten der synchronen Reizprobe in Mikrosekunden. -/
theorem configured_delay_usable : UsableDelay 500 50 3650 800 3000 := by
  unfold UsableDelay
  decide

end Research.RecruitedForecast
