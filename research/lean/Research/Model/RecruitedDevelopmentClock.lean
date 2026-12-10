module

public import Mathlib.Data.Nat.Basic

public section

/-! # Koinzidenzbildung ausgelöst durch vorhandene Spike-Zeitstempel

Das Modell betrachtet eine Schicht, einen jüngsten Spike und den zuletzt
gespeicherten Spike einer weiteren Quelle. Die Regeln gelten für exakte
Zeitstempel und ein geschlossenes Fenster. Spikes und Gewichte selbst
werden vom zugrunde liegenden neuronalen Modell bestimmt.
-/

namespace Research.RecruitedDevelopmentClock

/-- Eine beobachtete Quelle liegt höchstens `maxAge` vor der Auswertung
und höchstens `window` vor dem jüngsten Spike in ihrer Schicht. -/
def Visible (maxAge window now newest source : ℕ) : Prop :=
  source ≤ newest ∧ newest ≤ now ∧ now - source ≤ maxAge ∧ newest - source ≤ window

/-- Direkt beim jüngsten Spike genügt der Abstand der beiden Spikes. -/
theorem visible_at_newest {maxAge window newest source : ℕ} (h : source ≤ newest) :
    Visible maxAge window newest newest source ↔ newest - source ≤ min maxAge window := by
  simp [Visible, h, le_min_iff]

/-- Solange die Altersgrenze eingehalten bleibt und kein neuer Spike
die Schichtbeobachtung verändert, ist die Sichtbarkeit beim späteren
Prüfpunkt dieselbe wie direkt nach dem jüngsten Spike. -/
theorem visible_before_expiry {maxAge window now newest source : ℕ}
    (horder : newest ≤ now) (hfresh : now - source ≤ maxAge) :
    Visible maxAge window now newest source ↔ Visible maxAge window newest newest source := by
  have hnewest : newest - source ≤ maxAge :=
    Nat.le_trans (Nat.sub_le_sub_right horder source) hfresh
  simp [Visible, horder, hfresh, hnewest]

/-- Eine gemeinsame Zeitverschiebung verändert die lokale Beobachtung nicht. -/
theorem visible_shift {maxAge window now newest source : ℕ} (shift : ℕ) :
    Visible maxAge window (now + shift) (newest + shift) (source + shift) ↔
      Visible maxAge window now newest source := by
  simp [Visible, Nat.add_sub_add_right]

/-- Auch beim unmittelbaren Spike-Auslöser liegt der zweite Randpunkt
des geschlossenen Fensters noch innerhalb der Beobachtung. -/
theorem visible_at_closed_edge (start window maxAge : ℕ) (h : window ≤ maxAge) :
    Visible maxAge window (start + window) (start + window) start := by
  exact (visible_at_newest (Nat.le_add_right start window)).mpr (by omega)

/-- Ein größerer Abstand bleibt auch bei beliebig gewähltem Prüfzeitpunkt
außerhalb des lokalen Fensters. -/
theorem outside_window_remains_excluded {maxAge window now newest source : ℕ}
    (h : window < newest - source) : ¬ Visible maxAge window now newest source :=
  fun hvisible => (Nat.not_le_of_lt h) hvisible.2.2.2

end Research.RecruitedDevelopmentClock
