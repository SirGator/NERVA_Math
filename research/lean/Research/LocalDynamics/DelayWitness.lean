module

public import Research.LocalDynamics.DelayConsistency

@[expose] public section

/-! E-30 stores the strict evidence for a pair in one symmetric bit.
A candidate's weak evidence is tracked separately. -/
namespace Research.LocalDynamics.DelayWitness

open DelayTolerance

variable {Candidate : Type*}

abbrev Block (Candidate : Type*) := List (Measurement Candidate)

theorem observed_difference_comm (block : Block Candidate) (first second : Candidate) :
    observedDifference block first second = observedDifference block second first := by
  have pointwise : observedDifferenceAt first second = observedDifferenceAt second first := by
    funext measurement
    cases hs : measurement.sensor <;> simp [observedDifferenceAt, differenceAt, hs, eq_comm]
  unfold observedDifference
  rw [pointwise]

def Weak (block : Block Candidate) (candidate other : Candidate) : Prop :=
  2 * loss block candidate ≤ observedDifference block candidate other

def Strict (block : Block Candidate) (candidate other : Candidate) : Prop :=
  2 * loss block candidate < observedDifference block candidate other

/-- A strict witness for the other candidate cannot occur in a block where
the selected candidate meets its weak bound. -/
theorem weak_precludes_other_strict {block : Block Candidate} {candidate other : Candidate}
    (weak : Weak block candidate other) :
    ¬ Strict block other candidate := by
  intro strict
  unfold Weak at weak
  unfold Strict at strict
  rw [observed_difference_comm block other candidate] at strict
  have together := observed_difference_le_losses block candidate other
  omega

theorem strict_exists_iff_pair_exists {blocks : List (Block Candidate)}
    {candidate other : Candidate} (survives : ∀ block ∈ blocks, Weak block candidate other) :
    (∃ block ∈ blocks, Strict block candidate other) ↔
      ∃ block ∈ blocks, Strict block candidate other ∨ Strict block other candidate := by
  constructor
  · rintro ⟨block, member, strict⟩
    exact ⟨block, member, Or.inl strict⟩
  · rintro ⟨block, member, strict | strict⟩
    · exact ⟨block, member, strict⟩
    · exact (weak_precludes_other_strict (survives block member) strict).elim

def strictAt (candidate other : Candidate) (block : Block Candidate) : Bool :=
  decide (2 * loss block candidate < observedDifference block candidate other)

def weakAt (candidate other : Candidate) (block : Block Candidate) : Bool :=
  decide (2 * loss block candidate ≤ observedDifference block candidate other)

def pairWitnessAt (first second : Candidate) (block : Block Candidate) : Bool :=
  strictAt first second block || strictAt second first block

def pairWitness (first second : Candidate) (blocks : List (Block Candidate)) : Bool :=
  blocks.foldl (fun seen block => seen || pairWitnessAt first second block) false

def weakAcross (candidate other : Candidate) (blocks : List (Block Candidate)) : Bool :=
  blocks.foldl (fun survives block => survives && weakAt candidate other block) true

def rowSurvives (candidate : Candidate) (others : List Candidate)
    (blocks : List (Block Candidate)) : Bool :=
  others.foldl (fun survives other => survives && weakAcross candidate other blocks) true

private theorem fold_or_true {α : Type*} (mark : α → Bool) (initial : Bool) (items : List α) :
    items.foldl (fun seen item => seen || mark item) initial = true ↔
      initial = true ∨ ∃ item ∈ items, mark item = true := by
  induction items generalizing initial with
  | nil => simp
  | cons item rest ih =>
      simp only [List.foldl_cons, ih, Bool.or_eq_true, List.exists_mem_cons_iff, or_assoc]

private theorem fold_and_true {α : Type*} (mark : α → Bool) (initial : Bool) (items : List α) :
    items.foldl (fun good item => good && mark item) initial = true ↔
      initial = true ∧ ∀ item ∈ items, mark item = true := by
  induction items generalizing initial with
  | nil => simp
  | cons item rest ih =>
      simp only [List.foldl_cons, ih, Bool.and_eq_true, List.forall_mem_cons, and_assoc]

theorem pair_witness_eq_true (first second : Candidate) (blocks : List (Block Candidate)) :
    pairWitness first second blocks = true ↔
      ∃ block ∈ blocks, Strict block first second ∨ Strict block second first := by
  rw [pairWitness, fold_or_true]
  simp [pairWitnessAt, strictAt, Strict]

theorem pair_witness_comm (first second : Candidate) (blocks : List (Block Candidate)) :
    pairWitness first second blocks = pairWitness second first blocks := by
  apply Bool.eq_iff_iff.mpr
  rw [pair_witness_eq_true, pair_witness_eq_true]
  constructor <;> rintro ⟨block, member, strict⟩ <;>
    exact ⟨block, member, or_comm.mp strict⟩

theorem weak_across_eq_true (candidate other : Candidate) (blocks : List (Block Candidate)) :
    weakAcross candidate other blocks = true ↔ ∀ block ∈ blocks, Weak block candidate other := by
  rw [weakAcross, fold_and_true]
  simp [weakAt, Weak]

theorem row_survives_eq_true (candidate : Candidate) (others : List Candidate)
    (blocks : List (Block Candidate)) :
    rowSurvives candidate others blocks = true ↔
      ∀ other ∈ others, ∀ block ∈ blocks, Weak block candidate other := by
  rw [rowSurvives, fold_and_true]
  simp only [true_and, weak_across_eq_true]

theorem pair_witness_for_survivor {candidate other : Candidate}
    {blocks : List (Block Candidate)} (survives : weakAcross candidate other blocks = true) :
    pairWitness candidate other blocks = true ↔
      ∃ block ∈ blocks, Strict block candidate other := by
  rw [pair_witness_eq_true]
  exact (strict_exists_iff_pair_exists ((weak_across_eq_true candidate other blocks).mp survives)).symm

/-- A row of weak evidence and one symmetric witness bit per opponent
recover the uncompressed block certificate. -/
theorem compressed_row_certificate_iff (candidate : Candidate) (others : List Candidate)
    (blocks : List (Block Candidate)) :
    (rowSurvives candidate others blocks = true ∧
      ∀ other ∈ others, pairWitness candidate other blocks = true) ↔
    ∀ other ∈ others, (∀ block ∈ blocks, Weak block candidate other) ∧
      ∃ block ∈ blocks, Strict block candidate other := by
  rw [row_survives_eq_true]
  constructor
  · rintro ⟨survives, witnesses⟩ other member
    have weak := survives other member
    have bit := (weak_across_eq_true candidate other blocks).mpr weak
    exact ⟨weak, (pair_witness_for_survivor bit).mp (witnesses other member)⟩
  · intro certificate
    refine ⟨fun other member => (certificate other member).1, ?_⟩
    intro other member
    obtain ⟨weak, witness⟩ := certificate other member
    have bit := (weak_across_eq_true candidate other blocks).mpr weak
    exact (pair_witness_for_survivor bit).mpr witness

/-- With the complete opponent list the streaming bits implement precisely
the local certificate. Sensor class coverage is checked separately. -/
theorem compressed_iff_locally_certified (candidate : Candidate) (others : List Candidate)
    (blocks : List (Block Candidate)) (complete : ∀ other, other ∈ others ↔ other ≠ candidate) :
    (rowSurvives candidate others blocks = true ∧
      ∀ other ∈ others, pairWitness candidate other blocks = true) ↔
    DelayConsistency.LocallyCertified blocks candidate := by
  rw [compressed_row_certificate_iff]
  constructor
  · intro rows
    exact ⟨fun other h => (rows other ((complete other).mpr h)).1,
      fun other h => (rows other ((complete other).mpr h)).2⟩
  · rintro ⟨weak, strict⟩ other member
    have h := (complete other).mp member
    exact ⟨weak other h, strict other h⟩

/-- A pair bit merges two consecutive groups of blocks by disjunction. -/
theorem pair_witness_append (first second : Candidate) (left right : List (Block Candidate)) :
    pairWitness first second (left ++ right) =
      (pairWitness first second left || pairWitness first second right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, pair_witness_eq_true, List.mem_append]
  constructor
  · rintro ⟨block, (member | member), strict⟩
    · exact Or.inl ⟨block, member, strict⟩
    · exact Or.inr ⟨block, member, strict⟩
  · rintro (⟨block, member, strict⟩ | ⟨block, member, strict⟩)
    · exact ⟨block, Or.inl member, strict⟩
    · exact ⟨block, Or.inr member, strict⟩

/-- A weak survival bit merges two consecutive groups of blocks by
conjunction. -/
theorem weak_across_append (candidate other : Candidate) (left right : List (Block Candidate)) :
    weakAcross candidate other (left ++ right) =
      (weakAcross candidate other left && weakAcross candidate other right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, weak_across_eq_true, List.mem_append]
  constructor
  · intro survive
    exact ⟨fun block member => survive block (Or.inl member),
      fun block member => survive block (Or.inr member)⟩
  · rintro ⟨onLeft, onRight⟩ block (member | member)
    · exact onLeft block member
    · exact onRight block member

end Research.LocalDynamics.DelayWitness
