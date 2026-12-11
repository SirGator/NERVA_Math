import Lean.Elab.Tactic.Omega

/-! A finite, operational hypothesis for the GUI scaling experiment.
Scores are percentages in basis points. A sweep varies one factor at a
time, with evenly spaced levels (e.g. doublings for processing neurons). -/

namespace Research.GuiScaling

structure Configuration where
  sensorChannels : Nat
  actionCount : Nat
  processingNeurons : Nat
  deriving DecidableEq

inductive Factor where
  | sensor | motor | processing
  deriving DecidableEq

def Configuration.level (c : Configuration) : Factor → Nat
  | .sensor => c.sensorChannels
  | .motor => c.actionCount
  | .processing => c.processingNeurons

/-- A controlled sweep holds the other two measured factors fixed. -/
def ControlledSweep (factor : Factor) (config : Fin n → Configuration) : Prop :=
  (∀ i j : Fin n, i < j → (config i).level factor < (config j).level factor) ∧
  (∀ other : Factor, other ≠ factor →
    ∀ i j : Fin n, (config i).level other = (config j).level other)

abbrev Score := Fin 10001

/-- At least two adjacent small changes, then a gain that persists for at
least one additional tested level. Subsequent tested levels must also
stay above the pre-transition score by at least the specified gain. -/
def PlateauThenJump (scores : Fin n → Score) (tolerance gain : Nat)
    (start boundary : Fin n) : Prop :=
  tolerance < gain ∧
  start.val + 2 ≤ boundary.val ∧
  boundary.val + 2 < n ∧
  (∀ i j : Fin n, start ≤ i → j ≤ boundary → j.val = i.val + 1 →
    (scores i).val ≤ (scores j).val + tolerance ∧
    (scores j).val ≤ (scores i).val + tolerance) ∧
  (∀ j : Fin n, boundary < j → (scores boundary).val + gain ≤ (scores j).val)

/-- A plateau and jump across adjacent levels rules out a constant
nonnegative gain per level on the same sweep. -/
theorem no_constant_gain {scores : Fin n → Score} {tolerance gain : Nat}
    {start boundary : Fin n} (h : PlateauThenJump scores tolerance gain start boundary) :
    ¬ ∃ step : Nat, ∀ i j : Fin n, j.val = i.val + 1 →
      (scores j).val = (scores i).val + step := by
  obtain ⟨small, gap, room, plateau, jump⟩ := h
  rintro ⟨step, constant⟩
  let next : Fin n := ⟨start.val + 1, by omega⟩
  let after : Fin n := ⟨boundary.val + 1, by omega⟩
  have hn : next ≤ boundary := by change start.val + 1 ≤ boundary.val; omega
  have ha : boundary < after := by change boundary.val < boundary.val + 1; omega
  have flat := (plateau start next (Nat.le_refl _) hn rfl).2
  have rise := jump after ha
  have first := constant start next rfl
  have last := constant boundary after rfl
  omega

private def syntheticScores (i : Fin 5) : Score :=
  if i.val ≤ 2 then 2000 else 4000

example : PlateauThenJump syntheticScores 300 1500 (0 : Fin 5) (2 : Fin 5) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro i j _ hj adjacent
    change j.val ≤ 2 at hj
    have hi : i.val ≤ 2 := by omega
    simp [syntheticScores, hi, hj]
  · intro j hj
    change 2 < j.val at hj
    have high : ¬ j.val ≤ 2 := by omega
    simp [syntheticScores, high] <;> decide

end Research.GuiScaling
