module

public import Research.LocalDynamics.DelayTolerance

@[expose] public section

namespace Research.LocalDynamics.DelayConsistency

open DelayTolerance

variable {Candidate : Type*}

/-- Every block satisfies the non-strict version of the distance test. -/
def WeakLocal (blocks : List (List (Measurement Candidate))) (candidate : Candidate) : Prop :=
  ∀ other, other ≠ candidate → ∀ block ∈ blocks,
    2 * loss block candidate ≤ observedDifference block candidate other

/-- Each rival requires a strict witness somewhere in the window. The
witnessing block may vary with the rival. -/
def LocallyCertified (blocks : List (List (Measurement Candidate))) (candidate : Candidate) : Prop :=
  WeakLocal blocks candidate ∧
    ∀ other, other ≠ candidate → ∃ block ∈ blocks,
      2 * loss block candidate < observedDifference block candidate other

theorem twice_loss_flatten (blocks : List (List (Measurement Candidate))) (candidate : Candidate) :
    2 * loss blocks.flatten candidate =
      (blocks.map fun block => 2 * loss block candidate).sum := by
  induction blocks with
  | nil => simp [loss]
  | cons block remaining ih =>
      simp only [loss, List.flatten_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons] at *
      omega

theorem observed_difference_flatten (blocks : List (List (Measurement Candidate)))
    (first second : Candidate) :
    observedDifference blocks.flatten first second =
      (blocks.map fun block => observedDifference block first second).sum := by
  induction blocks with
  | nil => simp [observedDifference]
  | cons block remaining ih =>
      simp only [observedDifference, List.flatten_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons] at *
      rw [ih]

private theorem mapped_sum_le {Block : Type*} (blocks : List Block) (left right : Block → ℕ)
    (h : ∀ block ∈ blocks, left block ≤ right block) :
    (blocks.map left).sum ≤ (blocks.map right).sum := by
  induction blocks with
  | nil => simp
  | cons block rest ih =>
      have hhead := h block List.mem_cons_self
      have htail := ih (fun other hmem => h other (List.mem_cons_of_mem _ hmem))
      simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add hhead htail

private theorem mapped_sum_lt_iff {Block : Type*} (blocks : List Block) (left right : Block → ℕ)
    (h : ∀ block ∈ blocks, left block ≤ right block) :
    (blocks.map left).sum < (blocks.map right).sum ↔ ∃ block ∈ blocks, left block < right block := by
  induction blocks with
  | nil => simp
  | cons block rest ih =>
      have hhead := h block List.mem_cons_self
      have weakRest : ∀ other ∈ rest, left other ≤ right other :=
        fun other hmem => h other (List.mem_cons_of_mem _ hmem)
      have htail := mapped_sum_le rest left right weakRest
      simp only [List.map_cons, List.sum_cons]
      constructor
      · intro hsum
        by_cases headStrict : left block < right block
        · exact ⟨block, List.mem_cons_self, headStrict⟩
        · have restStrict : (rest.map left).sum < (rest.map right).sum := by omega
          obtain ⟨other, hmem, strict⟩ := (ih weakRest).mp restStrict
          exact ⟨other, List.mem_cons_of_mem _ hmem, strict⟩
      · rintro ⟨other, hmem, strict⟩
        rcases List.mem_cons.mp hmem with heq | hmem
        · subst other
          omega
        · have restStrict := (ih weakRest).mpr ⟨other, hmem, strict⟩
          omega

/-- A strictly positive aggregate gap plus the non-strict block checks is
equivalent to a positive witness for each rival among those same blocks. -/
theorem locally_certified_iff {blocks : List (List (Measurement Candidate))} {candidate : Candidate} :
    LocallyCertified blocks candidate ↔ Certified blocks.flatten candidate ∧ WeakLocal blocks candidate := by
  constructor
  · rintro ⟨weak, witnesses⟩
    refine ⟨?_, weak⟩
    intro other different
    rw [twice_loss_flatten, observed_difference_flatten]
    exact (mapped_sum_lt_iff blocks _ _ (weak other different)).mpr (witnesses other different)
  · rintro ⟨certificate, weak⟩
    refine ⟨weak, ?_⟩
    intro other different
    have hc := certificate other different
    rw [twice_loss_flatten, observed_difference_flatten] at hc
    exact (mapped_sum_lt_iff blocks _ _ (weak other different)).mp hc

theorem locally_certified_unique {blocks : List (List (Measurement Candidate))}
    {first second : Candidate} (hfirst : LocallyCertified blocks first)
    (hsecond : LocallyCertified blocks second) : first = second :=
  certified_unique ((locally_certified_iff.mp hfirst).1) ((locally_certified_iff.mp hsecond).1)

/-- A rival that makes fewer mistakes in any block invalidates even the
non-strict block check for this candidate. -/
theorem local_loss_veto {blocks : List (List (Measurement Candidate))}
    {block : List (Measurement Candidate)} {candidate rival : Candidate} (hmem : block ∈ blocks)
    (better : loss block rival < loss block candidate) : ¬ WeakLocal blocks candidate := by
  intro weak
  have different : rival ≠ candidate := by
    rintro rfl
    omega
  have hmargin := weak rival different block hmem
  have htriangle := observed_difference_le_losses block candidate rival
  omega

theorem local_loss_vetoes_certificate {blocks : List (List (Measurement Candidate))}
    {block : List (Measurement Candidate)} {candidate rival : Candidate} (hmem : block ∈ blocks)
    (better : loss block rival < loss block candidate) : ¬ LocallyCertified blocks candidate :=
  fun certificate => local_loss_veto hmem better certificate.1

/-- Per-block upper bounds on errors and erasures suffice when they meet the
same weak and strict checks against the full prediction distances. -/
theorem locally_certified_of_budgets {blocks : List (List (Measurement Candidate))}
    {candidate : Candidate} (errorBudget missingBudget : List (Measurement Candidate) → ℕ)
    (errors : ∀ block ∈ blocks, loss block candidate ≤ errorBudget block)
    (erasures : ∀ block ∈ blocks, missing block ≤ missingBudget block)
    (weak : ∀ other, other ≠ candidate → ∀ block ∈ blocks,
      2 * errorBudget block + missingBudget block ≤ difference block candidate other)
    (strict : ∀ other, other ≠ candidate → ∃ block ∈ blocks,
      2 * errorBudget block + missingBudget block < difference block candidate other) :
    LocallyCertified blocks candidate := by
  constructor
  · intro other different block hmem
    have he := errors block hmem
    have hm := erasures block hmem
    have hw := weak other different block hmem
    have hd := difference_le_observed_add_missing block candidate other
    omega
  · intro other different
    obtain ⟨block, hmem, hs⟩ := strict other different
    refine ⟨block, hmem, ?_⟩
    have he := errors block hmem
    have hm := erasures block hmem
    have hd := difference_le_observed_add_missing block candidate other
    omega

end Research.LocalDynamics.DelayConsistency
