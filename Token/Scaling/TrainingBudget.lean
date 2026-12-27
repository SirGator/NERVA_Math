import Token.Scaling.ModelSize

namespace NERVA.Token

/-- Full-precision AdamW parameter values, gradients and two moments,
assuming one FP32 array for each. -/
def fp32AdamWParameterBytes (parameters : ℕ) : ℕ :=
  4 * parameters + 4 * parameters + 4 * parameters + 4 * parameters

theorem fp32AdamWParameterBytes_eq (parameters : ℕ) :
    fp32AdamWParameterBytes parameters = 16 * parameters := by
  unfold fp32AdamWParameterBytes
  omega

/-- A necessary capacity condition when all four arrays are resident. -/
theorem fp32AdamWParameterBytes_le_iff (parameters capacity : ℕ) :
    fp32AdamWParameterBytes parameters ≤ capacity ↔ parameters ≤ capacity / 16 := by
  rw [fp32AdamWParameterBytes_eq]
  omega

example : 12 * 2 ^ 30 < fp32AdamWParameterBytes 1_000_000_000 := by decide

/-- Two FP32 fields for each candidate edge at every recorded backbone step.
`tokens` and `tapes` count the simultaneously retained positions and sequences. -/
def ModelSize.edgeTapeFieldsBytes (model : ModelSize) (tokens tapes : ℕ) : ℕ :=
  8 * model.backboneOps * tokens * tapes

/-- Segment replay bounds these two dense fields by reducing concurrently
recorded positions and tapes. Other stored state is outside the equation. -/
theorem ModelSize.edgeTapeFieldsBytes_replay_le (model : ModelSize)
    {context batch segment replayTapes : ℕ}
    (hsegment : segment ≤ context) (htapes : replayTapes ≤ batch) :
    model.edgeTapeFieldsBytes segment replayTapes ≤ model.edgeTapeFieldsBytes context batch := by
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hsegment) htapes

/-- For a fixed number of simultaneously retained tapes, invert the budget
for the two dense edge fields. A zero per-token count leaves the segment
unconstrained by this particular budget. -/
theorem ModelSize.edgeTapeFieldsBytes_budget_iff (model : ModelSize)
    (segment tapes capacity : ℕ) :
    model.edgeTapeFieldsBytes segment tapes ≤ capacity ↔
      8 * model.backboneOps * tapes = 0 ∨
        segment ≤ capacity / (8 * model.backboneOps * tapes) := by
  let perToken := 8 * model.backboneOps * tapes
  have hcount : model.edgeTapeFieldsBytes segment tapes = segment * perToken := by
    unfold ModelSize.edgeTapeFieldsBytes perToken
    ac_rfl
  change _ ↔ perToken = 0 ∨ segment ≤ capacity / perToken
  rw [hcount]
  by_cases h : perToken = 0
  · simp [h]
  · simp [h, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]

/-- Candidate edge slots in a fixed-depth training run with one pruning event.
All updates use the same number of target tokens and internal steps. The removed
edges are present through the update at whose end they are removed. Routing,
backward passes, readout work and optimizer cost are outside this count. -/
def pruningTrainingEdgeSlots (retained removed updates before targets steps : ℕ) : ℕ :=
  (retained * updates + removed * before) * targets * steps

/-- Separate counting of the two graph sizes gives the same budget. -/
theorem pruningTrainingEdgeSlots_phases (retained removed before after targets steps : ℕ) :
    pruningTrainingEdgeSlots retained removed (before + after) before targets steps =
      ((retained + removed) * before + retained * after) * targets * steps := by
  unfold pruningTrainingEdgeSlots
  rw [Nat.mul_add retained, Nat.add_mul retained]
  ac_rfl

/-- Delaying pruning by a fixed number of updates adds exactly the slots
associated with the removed edges during those updates. The delayed event
must still fall within the total update count for the schedule interpretation. -/
theorem pruningTrainingEdgeSlots_delay (retained removed updates before delay targets steps : ℕ) :
    pruningTrainingEdgeSlots retained removed updates (before + delay) targets steps =
      pruningTrainingEdgeSlots retained removed updates before targets steps +
        removed * delay * targets * steps := by
  unfold pruningTrainingEdgeSlots
  rw [Nat.mul_add removed, ← Nat.add_assoc, Nat.add_mul, Nat.add_mul]

example : pruningTrainingEdgeSlots 115_800 115_800 32 16 96 2 =
    pruningTrainingEdgeSlots 115_800 115_800 32 1 96 2 + 333_504_000 := by decide

/-- Block-mean key width for positive block size. The zero feature case
has no blocks, and the final nonempty block may be smaller than the others. -/
def associativeBlockKeys (features block : ℕ) : ℕ :=
  if features = 0 then 0 else (features - 1) / block + 1

/-- Bytes in the FP32 associative matrix of one session, excluding workspace
and any simultaneously retained snapshots. -/
def associativeMatrixBytes (features block : ℕ) : ℕ :=
  4 * features * associativeBlockKeys features block

theorem associativeBlockKeys_antitone (features : ℕ) {small large : ℕ}
    (hsmall : 0 < small) (hle : small ≤ large) :
    associativeBlockKeys features large ≤ associativeBlockKeys features small := by
  unfold associativeBlockKeys
  split
  · exact Nat.le_refl _
  · exact Nat.add_le_add_right (Nat.div_le_div_left hle hsmall) 1

theorem associativeMatrixBytes_block_le (features : ℕ) {small large : ℕ}
    (hsmall : 0 < small) (hle : small ≤ large) :
    associativeMatrixBytes features large ≤ associativeMatrixBytes features small :=
  Nat.mul_le_mul_left _ (associativeBlockKeys_antitone features hsmall hle)

example : associativeMatrixBytes 2413 16 = 1_457_452 := by decide
example : associativeMatrixBytes 2413 64 = 366_776 := by decide

/-! ### H96. Structural edits in three training phases

Each evaluation closes one window. An early transition discards the unused
windows of the current phase only. There are no scheduler resets. The host
supplies bounds on actual edits per window, independently of any thresholds
that trigger evaluation. Only the topology is frozen during fine-tuning. -/
namespace PhaseBudget

structure Windows where
  development : ℕ
  consolidation : ℕ

/-- Ranks 0, 1, 2 stand for development, consolidation and fine-tuning. -/
def rank : Windows → ℕ
  | ⟨_ + 1, _⟩ => 0
  | ⟨0, _ + 1⟩ => 1
  | ⟨0, 0⟩ => 2

def advance : Windows → Bool → Windows
  | ⟨d + 1, c⟩, stop => ⟨if stop then 0 else d, c⟩
  | ⟨0, c⟩, stop => ⟨0, if stop then 0 else c - 1⟩

/-- State just before window number t, indexed from zero. The actual
early-stop decisions can depend on all preceding evidence. -/
def schedule (w : Windows) (early : ℕ → Bool) : ℕ → Windows
  | 0 => w
  | t + 1 => advance (schedule w early t) (early t)

variable (w : Windows) (early : ℕ → Bool)

theorem rank_monotone : Monotone (fun t => rank (schedule w early t)) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [schedule]
  obtain ⟨_ | d, _ | c⟩ := schedule w early t
  · simp [advance, rank]
  · cases early t <;> cases c <;> simp [advance, rank]
  · simp [rank]
  · simp [rank]

theorem fine_tuning {t : ℕ} (ht : w.development + w.consolidation ≤ t) :
    schedule w early t = ⟨0, 0⟩ := by
  have countdown (n : ℕ) :
      (schedule w early n).development + (schedule w early n).consolidation ≤
        w.development + w.consolidation - n := by
    induction n with
    | zero => simp [schedule]
    | succ n ih =>
      rw [schedule]
      generalize schedule w early n = s at ih ⊢
      obtain ⟨_ | d, c⟩ := s <;> cases early n <;> simp [advance] at ih ⊢ <;> omega
  have h := countdown t
  generalize schedule w early t = s at h ⊢
  obtain ⟨d, c⟩ := s
  simp at h
  have hd : d = 0 := by omega
  have hc : c = 0 := by omega
  rw [hd, hc]

/-- Per-window caps in the two mutable phases. -/
def cap (a b : ℕ) : Windows → ℕ
  | ⟨_ + 1, _⟩ => a
  | ⟨0, _ + 1⟩ => b
  | ⟨0, 0⟩ => 0

def remaining (a b : ℕ) (s : Windows) : ℕ :=
  s.development * a + s.consolidation * b

variable (a b : ℕ)

private theorem charge (s : Windows) (stop : Bool) :
    cap a b s + remaining a b (advance s stop) ≤ remaining a b s ∧
    (stop = false → cap a b s + remaining a b (advance s stop) = remaining a b s) := by
  obtain ⟨_ | d, _ | c⟩ := s <;> cases stop <;>
    simp [cap, advance, remaining, Nat.succ_mul] <;> omega

/-- The bound accounts for both the realized edits in every prefix and
the entire remaining allowance, including windows after early transitions. -/
theorem prefix_bound (edits : ℕ → ℕ)
    (h : ∀ t, edits t ≤ cap a b (schedule w early t)) (n : ℕ) :
    (∑ t ∈ Finset.range n, edits t) + remaining a b (schedule w early n) ≤
      remaining a b w := by
  induction n with
  | zero => simp [schedule]
  | succ n ih =>
    rw [Finset.sum_range_succ, schedule, Nat.add_assoc]
    have bound := (charge a b (schedule w early n) (early n)).1
    exact (Nat.add_le_add_left ((Nat.add_le_add_right (h n) _).trans bound) _).trans ih

/-- No additional edits once fine-tuning has begun, even for an
arbitrarily long suffix. -/
theorem frozen_tail (edits : ℕ → ℕ)
    (h : ∀ t, edits t ≤ cap a b (schedule w early t))
    {n : ℕ} (hn : schedule w early n = ⟨0, 0⟩) (k : ℕ) :
    ∑ t ∈ Finset.range (n + k), edits t = ∑ t ∈ Finset.range n, edits t := by
  have fixed (i : ℕ) : schedule w early (n + i) = ⟨0, 0⟩ := by
    induction i with
    | zero => exact hn
    | succ i ih => simp [schedule, ih, advance]
  rw [Finset.sum_range_add]
  simp [show ∀ i, edits (n + i) = 0 from fun i => by simpa [fixed, cap] using h (n + i)]

/-- The counting bound is sharp if every window is taken and its cap
is fully used. This does not assert that any graph admits all those edits. -/
theorem full_budget {n : ℕ} (hn : w.development + w.consolidation ≤ n) :
    ∑ t ∈ Finset.range n, cap a b (schedule w (fun _ => false) t) = remaining a b w := by
  have balance (m : ℕ) :
      (∑ t ∈ Finset.range m, cap a b (schedule w (fun _ => false) t)) +
        remaining a b (schedule w (fun _ => false) m) = remaining a b w := by
    induction m with
    | zero => simp [schedule]
    | succ m ih =>
      rw [Finset.sum_range_succ, schedule, Nat.add_assoc, (charge a b _ false).2 rfl, ih]
  simpa [fine_tuning w _ hn, remaining] using balance n

/-- Ending development after one of two windows still leaves all three
consolidation windows. The remaining tail contributes no structural edits. -/
example : ∑ i ∈ Finset.range 8, cap 7 3 (schedule ⟨2, 3⟩ (fun t => t == 0) i) = 16 := by
  decide

end PhaseBudget

end NERVA.Token
