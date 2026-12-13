import Research.Cognitive.GoalFormation

/-! # Vorab festgelegte Zweischrittfolge (G16) -/

namespace Research

variable {Obs : Type}

/-- Dieselben beiden Auslöser gelten für beide Wege. Das Ziel bestimmt
die Reihenfolge zweier gegensätzlicher Aktionen. Beide Aktionen sind schon
vor der Ausführung intern ablesbar und werden anschließend ausgeführt. -/
def G16 (s : System Obs) (task : GoalTask Obs) (tick : Bool ↪ Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ ∀ b n,
    let st := s.run (task.prepared b n)
    let mid := s.advance st (tick false)
    let last := s.advance mid (tick true)
    let sign : ℝ := if b then 1 else -1
    gap ≤ sign * s.respond st (tick false) ∧ gap ≤ -sign * s.respond st (tick true) ∧
    gap ≤ sign * s.readout mid ∧ gap ≤ -sign * s.readout last

/-- Der Zwischenzustand muss das Ziel unterscheiden, obwohl der nächste
Auslöser identisch ist. Ein volles adressierbares G8 folgt daraus nicht. -/
theorem G16.needs_state {s : System Obs} {task : GoalTask Obs} {tick : Bool ↪ Obs} {gap : ℝ}
    (h : G16 s task tick gap) (n : ℕ) :
    s.advance (s.run (task.prepared false n)) (tick false) ≠
    s.advance (s.run (task.prepared true n)) (tick false) := by
  intro same
  have a := (h.2 false n).2.2.2
  have b := (h.2 true n).2.2.2
  simp only [Bool.false_eq_true, ↓reduceIte, same] at a b
  linarith [h.1]

end Research
