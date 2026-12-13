import Research.Framework

/-! # Verlaufsgesteuerte Zielwahl (G15) -/

namespace Research

variable {Obs : Type}

/-- Fest vorgegebene Episoden und eine gemeinsame neutrale Wartephase.
Die Zielwahl wird erst im internen Vergleich zweier Alternativen sichtbar. -/
structure GoalTask (Obs : Type) where
  experience : Bool → List Obs
  waitFor : Obs
  option : Bool ↪ Obs
  unseen : ∀ b c, option b ∉ experience c

def GoalTask.prepared (task : GoalTask Obs) (b : Bool) (n : ℕ) :=
  task.experience b ++ List.replicate n task.waitFor

def G15 (s : System Obs) (task : GoalTask Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ s.respond s.initial (task.option false) = s.respond s.initial (task.option true) ∧
  ∀ b n, let st := s.run (task.prepared b n)
         s.respond st (task.option (!b)) + gap ≤ s.respond st (task.option b)

/-- Derselbe Folgekontext muss zwei unterschiedliche Zustände vorfinden.
Eine zeitunabhängige Vorliebe für eine feste Option genügt nicht. -/
theorem G15.distinct_states {s : System Obs} {task : GoalTask Obs} {gap : ℝ}
    (h : G15 s task gap) (n : ℕ) :
    s.run (task.prepared false n) ≠ s.run (task.prepared true n) := by
  intro same
  have a := h.2.2 false n
  have b := h.2.2 true n
  simp only [Bool.not_false, Bool.not_true, same] at a b
  linarith [h.1]

end Research
