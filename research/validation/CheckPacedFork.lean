import Research.Model.PairedMotor

/-!
Paced continuation from the same saved prefix. A fresh guest starts with
empty physical history. The learner keeps its full state (including RNG,
clock and in-flight neural events) and the last motor echo. Each blind
probe is an independent fork from the respective suffix endpoint.

The equations describe an audited interface. They do not prove that the
serializer is complete, the guest is matched, any test file is unseen,
or that a host release causes an observable, persistent screen change.
-/
namespace Research.PacedFork
open PairedMotor

section Fork
variable {S K V : Type}

/-- K is the complete *sent* event at one step, including silence. A step
may contain a deterministic gate suppressing an unsent motor proposal. -/
structure Checkpoint (S K : Type) where
  neural : S
  pending : K

abbrev Core (S K V : Type) := S → K → V → S × K

def tick (core : Core S K V) (cp : Checkpoint S K) (view : V) : Checkpoint S K × K :=
  let next := core cp.neural cp.pending view
  (⟨next.1, next.2⟩, next.2)

variable (learn probe : Core S K V) (saved : Checkpoint S K)
    (dialogue free : World V K) (n : Nat)

def endpoint := (run (tick learn) dialogue saved n).1

/-- At step zero retain the pending copy. Thereafter use the last actual
emission. Restoring it does not send an extra event to the new guest. -/
theorem echo_exact :
    (endpoint learn saved dialogue n).pending =
      (run (tick learn) dialogue saved n).2.getLast?.getD saved.pending := by
  cases n with
  | zero => rfl
  | succ i => simp [endpoint, run, Grounding.dialogue, tick]

theorem fresh_start :
    seen (tick learn) dialogue saved 0 = dialogue [] ∧
    emitted (tick learn) dialogue saved 0 =
      (learn saved.neural saved.pending (dialogue [])).2 := ⟨rfl, rfl⟩

/-- Restoring the checkpoint reproduces an uninterrupted run if the
guest implements the old environment after its whole action prefix.
Changing the guest (dialogue versus free) removes that guarantee. -/
theorem continuation (m : Nat) :
    let prior := run (tick learn) dialogue saved n
    let suffix := run (tick learn) (fun xs => dialogue (prior.2 ++ xs)) prior.1 m
    run (tick learn) dialogue saved (n + m) = (suffix.1, prior.2 ++ suffix.2) := by
  induction m with
  | zero => simp [run, Grounding.dialogue]
  | succ m ih =>
    unfold run at *
    simp only [Grounding.dialogue]
    rw [show n.add m = n + m from rfl, ih]
    simp only [List.append_assoc]

/-- Two fresh file pairs, each with two targets. The indices are audit
coordinates only. Every run starts at the same endpoint within its arm.
No first probe output or state is forwarded into the second probe. -/
abbrev Files (V K : Type) := Bool → Bool → World V K

variable (files : Files V K) (window : Nat)

def answers (cp : Checkpoint S K) : Bool → Bool → K :=
  fun pair target => emitted (tick probe) (files pair target) cp window

/-- An outcome difference on either new pair requires a sensory witness
during the *suffix* and a changed checkpoint. A changed neural state is
only forced if the pending copies match. Any fixed external score is allowed. -/
theorem transfer_witness {Score : Type} (score : (Bool → Bool → K) → Score)
    (changed : score (answers probe files window (endpoint learn saved dialogue n)) ≠
      score (answers probe files window (endpoint learn saved free n))) :
    Witness (tick learn) dialogue free saved n ∧
    (endpoint learn saved dialogue n ≠ endpoint learn saved free n) ∧
    ((endpoint learn saved dialogue n).pending = (endpoint learn saved free n).pending →
      (endpoint learn saved dialogue n).neural ≠ (endpoint learn saved free n).neural) := by
  have differs : endpoint learn saved dialogue n ≠ endpoint learn saved free n :=
    fun h => changed (congrArg (fun cp => score (answers probe files window cp)) h)
  refine ⟨?_, differs, ?_⟩
  · rcases coupling (tick learn) dialogue free saved n with ⟨_, eq⟩ | h
    · exact (differs (congrArg Prod.fst eq)).elim
    · exact h
  · intro echo neural
    exact differs (by
      generalize endpoint learn saved dialogue n = a at *
      generalize endpoint learn saved free n = b at *
      cases a; cases b; simp_all)

-- Same saved state. One exposure changes only the pending copy. The two
-- subsequent tests produce opposite keys on *every* file, even though neither
-- probe consults its file and both neural states are still identical.
example :
    let expose : Core Unit Bool Bool := fun s _ x => (s, x)
    let repeatLast : Core Unit Bool Bool := fun s k _ => (s, k)
    let cp : Checkpoint Unit Bool := ⟨(), false⟩
    let a := endpoint expose cp (fun _ => true) 1
    let b := endpoint expose cp (fun _ => false) 1
    a.neural = b.neural ∧ a.pending ≠ b.pending ∧
      ∀ f : Files Bool Bool, ∀ i j,
        answers repeatLast f 0 a i j ≠ answers repeatLast f 0 b i j :=
  ⟨rfl, by decide, fun _ _ _ => Bool.false_ne_true.symm⟩
end Fork

section Timing
-- All times are elapsed integer milliseconds since the same request start.
-- Guest delay includes all extra scheduling, delivery and rendering time.
def ready (inference guest : Nat) := max inference 1200 + guest

/-- Require strict order. A tie needs an independent event-order witness.
The response must persist until the second sample to actually be seen. -/
def between (first second inference guest : Nat) :=
  first < ready inference guest ∧ ready inference guest < second

theorem between_iff (first second inference guest : Nat) :
    between first second inference guest ↔
      (first < 1200 + guest ∨ first < inference + guest) ∧
      1200 + guest < second ∧ inference + guest < second := by
  unfold between ready
  omega

/-- Sharp guarantee for independently varying nonnegative delays up to
specified budgets. The best case constrains the first sample, the worst
case constrains the second. -/
theorem budget_iff (first second maxInference maxGuest : Nat) :
    (∀ i ≤ maxInference, ∀ g ≤ maxGuest, between first second i g) ↔
      first < 1200 ∧ max maxInference 1200 + maxGuest < second := by
  unfold between ready
  constructor
  · intro h
    have fast := h 0 (Nat.zero_le _) 0 (Nat.zero_le _)
    have slow := h maxInference le_rfl maxGuest le_rfl
    omega
  · intro limits i hi g hg
    omega

-- Ideal 1050 ms spacing and a request starting 600 ms after the preceding
-- image. With inference complete by 1200 ms the guest has strictly less
-- than 300 ms. These are arithmetic examples, not measured latencies.
example : ∀ i ≤ 1200, ∀ g ≤ 299, between 450 1500 i g := by
  rw [budget_iff]
  decide

/-- An exact 1050 ms cadence with 550–700 ms offset leaves at worst
199 ms after the floor. Use measured timestamps if cadence can drift. -/
theorem offset_budget (offset inference guest : Nat) (lo : 550 ≤ offset) (hi : offset ≤ 700)
    (fast : inference ≤ 1200) (prompt : guest ≤ 199) :
    between (1050 - offset) (2100 - offset) inference guest := by
  unfold between ready
  omega

-- A late model answer misses the second image. Exact coincidence is
-- excluded too. A minimum frame spacing alone cannot bound the first image.
example : 1500 < ready 1460 50 ∧ ¬ between 450 1500 1460 50 ∧
    ¬ between 450 1500 1200 300 ∧ ¬ between 1600 2650 900 50 := by unfold between; decide

/-- A common 3 s pause after the prefix can drain this *one* request
started at or before the pause, provided the total latency fits.
The pause alone gives no such guarantee and does not evaluate perception. -/
theorem during_pause (start pause inference guest : Nat)
    (submitted : start ≤ pause) (budget : ready inference guest < 3000) :
    start + ready inference guest < pause + 3000 := by omega

example : 3000 < ready 3100 0 := by decide
end Timing

end Research.PacedFork
