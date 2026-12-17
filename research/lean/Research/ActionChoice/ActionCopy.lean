module

public import Research.ActionChoice.History

@[expose] public section

/-! LR-0090-H. A fixed rule receives the issued action and an observed
outcome. The paired intervention is an external comparison. Its result
does not enter the learner. Timing is measured in signed integer ticks. -/
namespace Research.ActionChoice.ActionCopy

variable {State Action Sample Readout : Type*}

/-- The local learner receives its actual issued action alongside the
sensory value. The action copy does not add a counterfactual outcome. -/
def copiedPath (choose : State → Action) (learn : State → Action × Sample → State)
    (world : ℕ → Action → Sample) (initial : State) : ℕ → State :=
  History.path choose (fun s a x => learn s (a, x)) world initial

theorem same_copy_run (choose : State → Action) (learn : State → Action × Sample → State)
    (left right : ℕ → Action → Sample) (initial : State) (read : State → Readout) (n : ℕ)
    (observed : ∀ i < n, let a := choose (copiedPath choose learn left initial i)
                         left i a = right i a) :
    read (copiedPath choose learn left initial n) =
      read (copiedPath choose learn right initial n) :=
  congrArg read (History.observed_path (choose := choose)
    (step := fun s a x => learn s (a, x)) (s := initial) observed)

/-- The outcome differs when only the action is varied at a fixed context. -/
def effectAt {Context Sample : Type*} (world : Context → Bool → Sample) (u : Context) : Prop :=
  world u true ≠ world u false

/-- The issued action in the observed regime equals the latent context.
A real action effect and an unrelated contextual effect can then give
identical observed pairs of action copy and outcome. -/
theorem common_cause_collision :
    ∃ causal incidental : Bool → Bool → Bool,
      (∀ u, (u, causal u u) = (u, incidental u u)) ∧
      (∀ u, effectAt causal u) ∧ (∀ u, ¬ effectAt incidental u) := by
  refine ⟨fun _ a => a, fun u _ => u, fun _ => rfl, ?_, ?_⟩
  · intro u
    simp [effectAt]
  · intro u
    simp [effectAt]

theorem no_observational_effect_test :
    ¬ ∃ decideEffect : Bool × Bool → Bool,
        ∀ (world : Bool → Bool → Bool) u,
          decideEffect (u, world u u) = true ↔ effectAt world u := by
  rintro ⟨test, correct⟩
  obtain ⟨causal, incidental, observed, effect, absent⟩ := common_cause_collision
  have yes := (correct causal false).2 (effect false)
  rw [observed false] at yes
  exact absent false ((correct incidental false).1 yes)

/-- At a matched background, a paired intervention cancels an additive
background contribution. The assumption applies to both actions. -/
theorem matched_intervention_gap (outcome contribution : Bool → ℤ) (background : ℤ)
    (same : ∀ a, outcome a = background + contribution a) :
    outcome true - outcome false = contribution true - contribution false := by
  rw [same true, same false]
  omega

def window (copy effect earliest latest : ℤ) : Prop :=
  earliest ≤ effect - copy ∧ effect - copy ≤ latest

theorem same_origin_window (motor copyDelay effectDelay earliest latest : ℤ) :
    window (motor + copyDelay) (motor + effectDelay) earliest latest ↔
      earliest ≤ effectDelay - copyDelay ∧ effectDelay - copyDelay ≤ latest := by
  unfold window
  omega

/-- The two timestamps may have different error budgets. Since either
timestamp can move each way independently, both window margins must
cover the sum of those budgets. -/
theorem robust_window_iff (copy effect earliest latest copyError effectError : ℤ)
    (ec : 0 ≤ copyError) (ee : 0 ≤ effectError) :
    (∀ c e, -copyError ≤ c → c ≤ copyError → -effectError ≤ e → e ≤ effectError →
      window (copy + c) (effect + e) earliest latest) ↔
      earliest + copyError + effectError ≤ effect - copy ∧
        effect - copy + copyError + effectError ≤ latest := by
  unfold window
  constructor
  · intro h
    have low := (h copyError (-effectError) (by omega) le_rfl le_rfl (by omega)).1
    have high := (h (-copyError) effectError le_rfl (by omega) (by omega) le_rfl).2
    exact ⟨by omega, by omega⟩
  · rintro ⟨low, high⟩ c e cl cu el eu
    exact ⟨by omega, by omega⟩

/-- A delayed copy can miss on the early side of its local interval:
the outcome precedes the earliest allowed response after that copy. -/
theorem shifted_copy_misses (copy effect shift earliest latest copyError effectError : ℤ)
    (late : effect - copy + copyError + effectError < shift + earliest)
    {c e : ℤ} (cl : -copyError ≤ c) (eu : e ≤ effectError) :
    ¬ window (copy + shift + c) (effect + e) earliest latest := by
  unfold window
  omega

/-- One resolved pair of potential pre- and postsynaptic events. The
identities represent the active input and output channels. -/
structure PairArrival where
  copy : Option Bool
  effect : Bool
  copyTick : ℤ
  effectTick : ℤ

def PairArrival.flipEffect (pair : PairArrival) : PairArrival :=
  { pair with effect := !pair.effect }

/-- In the additive reference model each synapse admits only its own
pre/post events and updates by a function of their local time difference. -/
def pairCredit (kernel : ℤ → ℤ) (action effect : Bool) (pair : PairArrival) : ℤ :=
  if pair.copy = some action ∧ pair.effect = effect then
    kernel (pair.effectTick - pair.copyTick)
  else 0

def credit (kernel : ℤ → ℤ) (pairs : List PairArrival) (action effect : Bool) : ℤ :=
  (pairs.map (pairCredit kernel action effect)).sum

def preference (kernel : ℤ → ℤ) (pairs : List PairArrival)
    (initial : Bool → ℤ) (action : Bool) : ℤ :=
  (initial true + credit kernel pairs action true) -
    (initial false + credit kernel pairs action false)

/-- From a symmetric start, a strict preference requires unequal accumulated
credit. Equal frequencies suffice to cancel only with equal credited timing. -/
theorem preference_drift (kernel : ℤ → ℤ) (pairs : List PairArrival)
    (initial : Bool → ℤ) (action : Bool) :
    preference kernel pairs initial action - (initial true - initial false) =
      credit kernel pairs action true - credit kernel pairs action false := by
  unfold preference
  omega

theorem flipped_effect_credit (kernel : ℤ → ℤ) (pairs : List PairArrival)
    (action effect : Bool) :
    credit kernel (pairs.map PairArrival.flipEffect) action effect =
      credit kernel pairs action (!effect) := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    simp only [credit, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have same : (!pair.effect) = effect ↔ pair.effect = !effect := by
      cases pair.effect <;> cases effect <;> decide
    simp [pairCredit, PairArrival.flipEffect, same]

/-- Holding the event times fixed and swapping outcome channels in every pair
reverses the learned change from the starting preference. -/
theorem flipped_effect_drift (kernel : ℤ → ℤ) (pairs : List PairArrival)
    (initial : Bool → ℤ) (action : Bool) :
    preference kernel (pairs.map PairArrival.flipEffect) initial action -
        (initial true - initial false) =
      - (preference kernel pairs initial action - (initial true - initial false)) := by
  rw [preference_drift, preference_drift, flipped_effect_credit, flipped_effect_credit]
  change credit kernel pairs action false - credit kernel pairs action true =
    - (credit kernel pairs action true - credit kernel pairs action false)
  omega

/-- A crossed block with matching local event times cannot impose a new
preference. This also covers a block with pre-existing bias. -/
theorem crossed_effect_preserves_preference (kernel : ℤ → ℤ) (pairs : List PairArrival)
    (initial : Bool → ℤ) (action : Bool) :
    preference kernel (pairs ++ pairs.map PairArrival.flipEffect) initial action =
      initial true - initial false := by
  have append (effect : Bool) :
      credit kernel (pairs ++ pairs.map PairArrival.flipEffect) action effect =
        credit kernel pairs action effect + credit kernel pairs action (!effect) := by
    rw [← flipped_effect_credit kernel pairs action effect]
    simp [credit, List.sum_append]
  rw [preference, append, append]
  change initial true + (credit kernel pairs action true + credit kernel pairs action false) -
      (initial false + (credit kernel pairs action false + credit kernel pairs action true)) =
    initial true - initial false
  omega

end Research.ActionChoice.ActionCopy
