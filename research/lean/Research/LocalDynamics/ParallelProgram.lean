module

public import Research.LocalDynamics.ProbeBalance

@[expose] public section

/-! E-39. The executable grid and its projection share one definition.
The local score proofs concern the intrinsic contact before any additional
consolidation or structural gate. Strength is expressed in quarters. -/
namespace Research.LocalDynamics.ParallelProgram

inductive Model where
  | A | B | C | D | E | F
  deriving DecidableEq

def Model.code : Model → String
  | .A => "A" | .B => "B" | .C => "C" | .D => "D" | .E => "E" | .F => "F"

structure Request where
  model : Model
  consolidation : ℕ
  pruning : ℕ
  deriving DecidableEq

/-- Absence of a mechanism makes its threshold unobservable to the rule. -/
structure Effective where
  model : Model
  consolidation : Option ℕ
  pruning : Option ℕ
  deriving DecidableEq

def project (r : Request) : Effective :=
  ⟨r.model,
    match r.model with
    | .D | .F => some r.consolidation
    | _ => none,
    match r.model with
    | .E | .F => some r.pruning
    | _ => none⟩

def canonical (r : Request) : Request :=
  ⟨r.model, (project r).consolidation.getD 2, (project r).pruning.getD 2⟩

theorem preserves_active (r : Request) : project (canonical r) = project r := by
  obtain ⟨m, _, _⟩ := r
  cases m <;> rfl

theorem canonical_idempotent (r : Request) : canonical (canonical r) = canonical r := by
  obtain ⟨m, _, _⟩ := r
  cases m <;> rfl

theorem same_canonical_iff (r s : Request) :
    canonical r = canonical s ↔ project r = project s := by
  constructor
  · intro h
    simpa only [preserves_active] using congrArg project h
  · intro h
    have hm : r.model = s.model := congrArg Effective.model h
    unfold canonical
    rw [h, hm]

/-- Initial state (including seed), inputs, and all other controls are
held fixed. The conclusion requires that only effective settings enter
the step function, including any RNG state transitions. -/
theorem same_dynamics {State Input : Type} (advance : Effective → State → Input → State)
    (initial : State) (inputs : List Input) {r s : Request}
    (shared : canonical r = canonical s) :
    inputs.foldl (advance (project r)) initial =
      inputs.foldl (advance (project s)) initial := by
  rw [(same_canonical_iff r s).mp shared]

def grid : List Request :=
  [Model.A, .B, .C, .D, .E, .F].flatMap fun m =>
    [2, 4].flatMap fun c => [2, 4].map fun p => ⟨m, c, p⟩

def representatives : List Request := (grid.map canonical).eraseDups

theorem grid_counts :
    grid.length = 24 ∧ grid.Nodup ∧ representatives.length = 11 ∧
    representatives.Nodup ∧ ∀ r ∈ representatives, r ∈ grid := by
  decide

theorem program_counts :
    grid.length * 5 * 10 = 1200 ∧ representatives.length * 5 * 10 = 550 := by
  rw [grid_counts.1, grid_counts.2.2.1]
  decide

inductive Reading where
  | own | opponent | unavailable | missing | ambiguous
  deriving DecidableEq

def valid (z : ℤ) : Prop := -4 ≤ z ∧ z ≤ 4

def step (z : ℤ) : Reading → ℤ
  | .own => min 4 (z + 1)
  | .opponent => max (-4) (z - 1)
  | _ => z

def strengthQ (z : ℤ) : ℤ := 3 + min 2 (max (-2) z)

theorem step_valid (r : Reading) {z : ℤ} (hz : valid z) : valid (step z r) := by
  unfold valid at *
  cases r <;> simp only [step] <;> omega

theorem stable (stream : List Reading) {z : ℤ} (hz : valid z) :
    valid (stream.foldl step z) := by
  induction stream generalizing z with
  | nil => exact hz
  | cons r _ ih => exact ih (step_valid r hz)

theorem strength_bounds (z : ℤ) : 1 ≤ strengthQ z ∧ strengthQ z ≤ 5 := by
  unfold strengthQ
  omega

theorem threshold (z : ℤ) : 4 ≤ strengthQ z ↔ 1 ≤ z := by
  unfold strengthQ
  omega

theorem no_loss (stream : List Reading) (z : ℤ)
    (unresolved : ∀ r ∈ stream, r ≠ .own ∧ r ≠ .opponent) :
    stream.foldl step z = z := by
  induction stream with
  | nil => rfl
  | cons r tail ih =>
      have hr := unresolved r (by simp)
      have h : step z r = z := by cases r <;> simp_all [step]
      rw [List.foldl_cons, h]
      exact ih fun r mem => unresolved r (List.mem_cons_of_mem _ mem)

theorem missing_vs_e38 (n : ℕ) :
    (List.replicate n Reading.missing).foldl step 0 = 0 ∧
    ProbeBalance.balance (List.replicate n 0) = -4 * (n : ℤ) := by
  constructor
  · apply no_loss
    intro r mem
    have h := (List.mem_replicate.mp mem).2
    subst r
    simp
  · simpa using ProbeBalance.recovery_balance n 0

theorem positive_run (n : ℕ) {z : ℤ} (hz : valid z) :
    (List.replicate n Reading.own).foldl step z = min 4 (z + n) := by
  induction n generalizing z with
  | zero =>
      unfold valid at hz
      simp [min_eq_right hz.2]
  | succ n ih =>
      rw [List.replicate_succ, List.foldl_cons, ih (step_valid _ hz)]
      simp only [step, Nat.cast_succ]
      omega

/-- The worst valid state requires exactly five successive confirmations.
The same five unobserved-origin false positives also suffice. -/
theorem five_suffice {z : ℤ} (hz : valid z) :
    4 ≤ strengthQ ((List.replicate 5 Reading.own).foldl step z) := by
  rw [threshold, positive_run 5 hz]
  unfold valid at hz
  omega

theorem five_necessary_from_floor (n : ℕ) :
    4 ≤ strengthQ ((List.replicate n Reading.own).foldl step (-4)) ↔ 5 ≤ n := by
  rw [threshold, positive_run n (by unfold valid; omega)]
  omega

/-- A missing response and an unavailable observation are different
physical cases with the same sensor record. No deterministic decoder
of that record alone can recover availability in both cases. -/
def sensor (available response : Bool) : Bool := available && response

theorem unavailable_alias :
    ¬ ∃ decode : Bool → Bool, ∀ available response : Bool,
      decode (sensor available response) = available := by
  rintro ⟨decode, h⟩
  have contra : false = true := (h false false).symm.trans (h true false)
  contradiction

/-- Five independent binary readings constitute one of 32 possible blocks.
The opponent choice is a real contradiction. Missing samples are excluded. -/
abbrev Bits := Fin 5 → Bool

def readings (b : Bits) : List Reading :=
  List.ofFn fun i => if b i then .own else .opponent

def belowThreshold (z : ℤ) : Finset Bits :=
  Finset.univ.filter fun b => strengthQ ((readings b).foldl step z) < 4

theorem at_most_31 {z : ℤ} (hz : valid z) : (belowThreshold z).card ≤ 31 := by
  have sub : belowThreshold z ⊂ (Finset.univ : Finset Bits) := by
    refine ⟨Finset.subset_univ _, fun h => ?_⟩
    have mem := h (Finset.mem_univ (fun _ : Fin 5 => true))
    have low := (Finset.mem_filter.mp mem).2
    simp only [readings, ite_true, List.ofFn_const] at low
    exact (not_lt_of_ge (five_suffice hz)) low
  have lt := Finset.card_lt_card sub
  simp [Bits] at lt
  omega

/-- Count paths that never attained threshold at any five-sample boundary.
Crossings inside a block would only reduce the surviving count further. -/
def survivors : ℕ → ℤ → ℕ
  | 0, _ => 1
  | n+1, z => ∑ b ∈ belowThreshold z, survivors n ((readings b).foldl step z)

theorem survivor_count (n : ℕ) {z : ℤ} (hz : valid z) : survivors n z ≤ 31 ^ n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
      rw [survivors, pow_succ']
      refine (Finset.sum_le_card_nsmul _ _ (31^n)
        (fun b _ => ih (stable (readings b) hz))).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (at_most_31 hz)

/-- Under a fair iid binary null, the fraction of surviving streams
goes to zero. This statement concerns the ungated contact only. -/
theorem eventual_crossing {z : ℤ} (hz : valid z) :
    Filter.Tendsto (fun n : ℕ => (survivors n z : ℝ) / 32 ^ n)
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n => by positivity) (g := fun n : ℕ => ((31 : ℝ)/32)^n) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  intro n
  rw [div_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast survivor_count n hz) (by positivity)

/-! Post-hoc cascade control. The gate checks agreement of the sender's
two messages, independently of the receiver's current prediction. -/
namespace Cascade

def gate (early late target : Bool) : Option Bool :=
  if early = late then some target else none

/-- Under a trustworthy late report, the accepted target belongs to
the input actually used at the receiver. -/
theorem accepted_target (g : Bool → Bool) {early late truth y : Bool}
    (trusted : late = truth) (passed : gate early late (g truth) = some y) :
    y = g early := by
  by_cases same : early = late
  · subst early
    subst late
    simpa [gate] using passed.symm
  · simp [gate, same] at passed

/-- A changed receiver mapping can pass even while its old prediction
is wrong. Five accepted confirmations suffice for the bare contact. -/
theorem changed_receiver (old new : Bool → Bool) (truth : Bool)
    (changed : old truth ≠ new truth) {z : ℤ} (hz : valid z) :
    gate truth truth (new truth) = some (new truth) ∧
    gate truth truth (new truth) ≠ some (old truth) ∧
    4 ≤ strengthQ ((List.replicate 5 Reading.own).foldl step z) := by
  exact ⟨by simp [gate], by simpa [gate] using Ne.symm changed, five_suffice hz⟩

/-- Both reports say false, the true input is true and the receiver
mapping is the identity. Agreement alone accepts a mislabeled pair. -/
theorem false_report :
    gate false false (id true) = some true ∧ id false ≠ true := by decide

/-- Both motor copies use the same delay. Their interval remains five
microseconds. The late report's age is measured at the receiver read. -/
def age (delay : ℕ) := 36 - (9 + delay)

theorem copy_spacing (d : ℕ) : (9 + d) - (4 + d) = 5 := by omega

theorem exact_window (d : ℕ) : age d = 6 ↔ d = 21 := by unfold age; omega

theorem tolerant_window (d : ℕ) :
    5 ≤ age d ∧ age d ≤ 7 ↔ 20 ≤ d ∧ d ≤ 22 := by unfold age; omega

end Cascade

end Research.LocalDynamics.ParallelProgram
