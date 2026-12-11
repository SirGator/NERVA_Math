import Lean.Elab.Tactic.Omega

/-! A finite, operational hypothesis for the GUI scaling experiment.
Scores are percentages in basis points. A sweep varies one factor at a
time, with evenly spaced levels (e.g. doublings for processing neurons). -/

namespace Research.GuiScaling

structure Configuration where
  sensorChannels : Nat
  actionCount : Nat
  processingNeurons : Nat
  trainingEpisodes : Nat
  deriving DecidableEq

inductive Factor where
  | sensor | motor | processing | training
  deriving DecidableEq

def Configuration.level (c : Configuration) : Factor → Nat
  | .sensor => c.sensorChannels
  | .motor => c.actionCount
  | .processing => c.processingNeurons
  | .training => c.trainingEpisodes

/-- A controlled sweep holds the other measured factors fixed. -/
def ControlledSweep (factor : Factor) (config : Fin n → Configuration) : Prop :=
  (∀ i j : Fin n, i < j → (config i).level factor < (config j).level factor) ∧
  (∀ other : Factor, other ≠ factor →
    ∀ i j : Fin n, (config i).level other = (config j).level other)

/-- Initial direct visual contacts in the recurrent A/D model. Each
sensor projects to four processing cells when at least four exist. -/
def visualContacts (sensors : Nat) := 4 * sensors

/-- With fixed positive sensor count, the mean number of direct contacts
per cell decreases strictly with size. Compare ratios by cross multiplication. -/
theorem visual_contacts_diluted {sensors small large : Nat} (hs : 0 < sensors)
    (_h : 4 ≤ small) (more : small < large) :
    visualContacts sensors * small < visualContacts sensors * large :=
  Nat.mul_lt_mul_of_pos_left more (by unfold visualContacts; omega)

/-- Counting only direct visual input, at least this many cells must lack
it. Recurrent paths can still activate these cells. -/
theorem missing_direct_inputs {inputs : List Nat} {sensors : Nat}
    (budget : inputs.sum = visualContacts sensors) :
    inputs.length - visualContacts sensors ≤ inputs.count 0 := by
  have enough : inputs.length ≤ inputs.sum + inputs.count 0 := by
    clear budget
    induction inputs with
    | nil => simp
    | cons x xs ih =>
      by_cases h : x = 0
      · subst x
        simp only [List.length_cons, List.sum_cons, List.count_cons_self]
        omega
      · simp only [List.length_cons, List.sum_cons, List.count_cons_of_ne h]
        omega
  omega

/-- In the balanced control, number the four connections of each
sensor consecutively, then cycle over a permutation of the cells.
The ranks here are relative to the two permutations. -/
def targetRank (cells sensor slot : Nat) : Nat := (4 * sensor + slot) % cells

theorem balanced_covers {sensors cells : Nat} (enough : cells ≤ visualContacts sensors)
    {cell : Nat} (valid : cell < cells) :
    ∃ sensor < sensors, ∃ slot < 4, targetRank cells sensor slot = cell := by
  unfold visualContacts at enough
  refine ⟨cell / 4, by omega, cell % 4, by omega, ?_⟩
  unfold targetRank
  rw [Nat.div_add_mod, Nat.mod_eq_of_lt valid]

theorem balanced_distinct {cells sensor a b : Nat} (many : 4 ≤ cells)
    (ha : a < 4) (hb : b < 4)
    (same : targetRank cells sensor a = targetRank cells sensor b) : a = b := by
  have recover (i : Nat) (hi : i < 4) :
      (targetRank cells sensor i + (cells - (4 * sensor) % cells)) % cells = i := by
    unfold targetRank
    rw [Nat.add_mod (4 * sensor), Nat.mod_eq_of_lt (show i < cells by omega),
        Nat.mod_add_mod]
    have bound := Nat.mod_lt (4 * sensor) (show 0 < cells by omega)
    rw [show (4 * sensor) % cells + i + (cells - (4 * sensor) % cells) = i + cells by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show i < cells by omega)]
  have lhs := recover a ha
  rw [same, recover b hb] at lhs
  exact lhs.symm

/-- Each length uses a prefix of one training schedule and evaluates
the resulting state on the same held-out episodes. Evaluation runs
independently on each probe and returns only a success flag. -/
def successesAt (trainStep : State → Episode → State)
    (test : State → Episode → Bool) (initial : State)
    (training probes : List Episode) (length : Nat) : Nat :=
  let trained := (training.take length).foldl trainStep initial
  (probes.filter (test trained)).length

theorem zero_training_is_initial (trainStep : State → Episode → State)
    (test : State → Episode → Bool) (initial : State) (training probes : List Episode) :
    successesAt trainStep test initial training probes 0 = (probes.filter (test initial)).length :=
  rfl

/-- Evaluating a checkpoint cannot depend on the training suffix. -/
theorem matched_prefix (trainStep : State → Episode → State)
    (test : State → Episode → Bool) (initial : State) (first later probes : List Episode) :
    successesAt trainStep test initial (first ++ later) probes first.length =
      (probes.filter (test (first.foldl trainStep initial))).length := by
  simp [successesAt]

/-- The success counter is insensitive to the ordering of independent probes. -/
theorem probe_order (trainStep : State → Episode → State)
    (test : State → Episode → Bool) (initial : State) (training : List Episode)
    {a b : List Episode} (length : Nat) (order : a.Perm b) :
    successesAt trainStep test initial training a length =
      successesAt trainStep test initial training b length :=
  (order.filter (test ((training.take length).foldl trainStep initial))).length_eq

/-- An oversized requested budget only reuses the fully consumed schedule. -/
theorem beyond_schedule_same (trainStep : State → Episode → State)
    (test : State → Episode → Bool) (initial : State) (training probes : List Episode)
    (length : Nat) (enough : training.length ≤ length) :
    successesAt trainStep test initial training probes length =
      successesAt trainStep test initial training probes training.length := by
  simp [successesAt, List.take_of_length_le enough]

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
