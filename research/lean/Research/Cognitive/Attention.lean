import Research.Goals

/-! # Selektive Aufmerksamkeit unter Ablenkung (G13) -/

namespace Research

variable {Obs : Type}

/-- Nach internem Kontextwechsel wird jeweils genau ein Bestandteil des
Reizpaares gelesen. Die beiden abgelesenen Werte haben positive Distanz. -/
def G13 (s : System Obs) (cue : Bool → Obs) (pair : (Bool × Bool) ↪ Obs)
    (gap : ℝ) : Prop :=
  0 < gap ∧ ∃ st, s.Reachable st ∧ ∃ code : Bool → ℝ,
    gap ≤ |code false - code true| ∧ ∀ side x y,
      s.respond (s.advance st (cue side)) (pair (x,y)) = code (if side then y else x)

/-- Ohne wirksamen Kontextwechsel wäre das gemischte Paar mehrdeutig. -/
theorem G13.context_change {s : System Obs} {cue : Bool → Obs}
    {pair : (Bool × Bool) ↪ Obs} {gap : ℝ} (h : G13 s cue pair gap) :
    ∃ st, s.Reachable st ∧ s.advance st (cue false) ≠ s.advance st (cue true) := by
  obtain ⟨hg, st, hr, code, dist, select⟩ := h
  refine ⟨st, hr, ?_⟩
  intro same
  have eq := select false false true
  rw [same, select] at eq
  simp at eq
  rw [eq, sub_self, abs_zero] at dist
  exact hg.not_ge dist

end Research
