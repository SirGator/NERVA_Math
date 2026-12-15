module

public import Research.Generalization.ErrorCorrection

@[expose] public section

/-! One score per candidate motor copy. A second candidate can supply
information unavailable to an isolated threshold. -/
namespace Research.Generalization.EffectCompetition

def accept (threshold expected rival : ℝ) : Prop :=
  threshold ≤ expected ∧ rival < expected

/-- Only the relative ordering is needed to reject a wrong but strong
match when both responses would have passed an isolated scalar gate. -/
theorem reciprocal_iff {t right wrong : ℝ} (above : t ≤ right) :
    (accept t right wrong ∧ ¬ accept t wrong right) ↔ wrong < right := by
  constructor
  · exact fun h => h.1.2
  · exact fun h => ⟨⟨above, h⟩, fun h' => (not_lt.mpr h.le) h'.2⟩

/-- A tie is silent even when both inputs are strong. -/
theorem tie_rejected (t x : ℝ) : ¬ accept t x x :=
  fun h => (lt_irrefl x) h.2

/-- Interval form for the recorded substitution and the enlarged,
correct action. It is not a universal bound on other images. -/
theorem crossed_intervals {bad good : ℝ}
    (b : 994 / 1000 ≤ bad) (g : good ≤ 987 / 1000) :
    ¬ ∃ t, bad < t ∧ t ≤ good := by
  rw [ErrorCorrection.threshold_exists_iff]
  linarith

/-- Between a faulty confirmation and a successful inverse, the entire
relevant state may repeat. This requires a fixed deterministic transition. -/
theorem repair_cycle {S : Type*} (step : S → S) {pending reversing : S}
    (mistake : step pending = reversing) (resume : step reversing = pending)
    (n : ℕ) : step^[2*n] pending = pending := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_succ_apply,
        Function.iterate_one, mistake, resume, ih]

theorem cycle_excludes_rest {S : Type*} (step : S → S) {pending reversing : S}
    (mistake : step pending = reversing) (resume : step reversing = pending)
    (diff : pending ≠ reversing) (n : ℕ) :
    step^[2*n+1] pending ≠ step^[2*n] pending := by
  rw [Function.iterate_succ_apply', repair_cycle step mistake resume, mistake]
  exact diff.symm

end Research.Generalization.EffectCompetition
