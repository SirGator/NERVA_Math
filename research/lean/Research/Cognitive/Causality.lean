import Research.Framework

/-! # Direkte Wirkung oder gemeinsame Ursache? (G12)

C bleibt innerhalb eines Versuchs konstant und ist unbekannt. Die
Beobachtung enthält nur A und B, keine Kennzeichnung der Welt. -/

namespace Research

namespace Causal

abbrev Action := Option Bool
abbrev View := Bool × Bool

/-- Ohne Eingriff ist A = C, ein Eingriff setzt A auf den gewählten Wert. -/
def observe (direct c : Bool) (a : Action) : View :=
  let x := a.getD c
  (x, if direct then x else c)

theorem passive_equal (cs : List Bool) :
    cs.map (fun c => observe true c none) = cs.map (fun c => observe false c none) := rfl

/-- Speichert, ob jemals verschiedene Werte auftraten. -/
noncomputable abbrev detector : System View where
  State := Bool
  initial := false
  advance := fun st p => st || (p.1 != p.2)
  reading := fun _ => 0
  respond := fun st _ => if st then -1 else 1
  memory := fun st _ => if st then 1 else 0
  readout := fun st => if st then -1 else 1

end Causal

open Causal

/-- Eine Entscheidung mit positiver Marge für alle vier verborgenen Fälle. -/
def G12 (s : System View) (plan : List Action) (gap : ℝ) : Prop :=
  0 < gap ∧ ∀ c,
    gap ≤ s.readout (s.run (plan.map (observe true c))) ∧
    s.readout (s.run (plan.map (observe false c))) ≤ -gap

/-- Jeder vorab festgelegte erfolgreiche Plan muss beide Werte setzen.
Die Aussage benötigt keinerlei Beschränkung der Zustandsgröße. -/
theorem G12.needs_both {s : System View} {plan : List Action} {gap : ℝ}
    (h : G12 s plan gap) (b : Bool) : some b ∈ plan := by
  by_contra absent
  have same : plan.map (observe true (!b)) = plan.map (observe false (!b)) := by
    apply List.map_congr_left
    intro a ha
    cases a with
    | none => rfl
    | some x =>
      have ne : x ≠ b := by rintro rfl; contradiction
      cases x <;> cases b <;> first | rfl | contradiction
  obtain ⟨pos, neg⟩ := h.2 (!b)
  rw [same] at pos
  linarith [h.1]

theorem Causal.two_actions : G12 detector [some false, some true] 1 := by
  refine ⟨by norm_num, ?_⟩
  intro c
  cases c <;> norm_num [System.run, System.runFrom, observe, detector]

end Research
