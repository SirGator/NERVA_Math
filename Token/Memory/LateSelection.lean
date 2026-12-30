import Token.Memory.ContextualGeneration

/-!
A late choice of either word in an ordered pair requires a common state
before the two possible suffixes. The only observation is the decoded
free continuation. A wrong or unfinished answer can have any distinct
label outside the correct words.
-/

namespace NERVA.Token.LateSelection

open ContinuousDynamics

variable {W Z X Y : Type} [DecidableEq W] [DecidableEq Z]

/-- Every variable that can affect generation must be part of the state. -/
def branches (net : System Z X Y) (feedback : Y → List X)
    (spell : (ℕ → Y) → W) (left right : List (Event X)) (z : Z) : W × W :=
  (spell (net.continuation feedback z left), spell (net.continuation feedback z right))

variable (pairs : Finset (W × W)) (state : W × W → Z) (read : Z → W × W)

/-- One success here means both instructions work for this orientation. -/
def both : Finset (W × W) := pairs.filter fun p => read (state p) = p

/-- Count distinct observed response pairs, even when both answers are wrong. -/
def diversity : ℕ := ((pairs.image state).image read).card

theorem observations :
    (both pairs state read).card ≤ diversity pairs state read ∧
    diversity pairs state read ≤ (pairs.image state).card := by
  refine ⟨Finset.card_le_card ?_, Finset.card_image_le⟩
  intro p hp
  obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_image.mpr ⟨state p, Finset.mem_image_of_mem state mem, eq⟩

def leftWins : Finset (W × W) := pairs.filter fun p => (read (state p)).1 = p.1

def rightWins : Finset (W × W) := pairs.filter fun p => (read (state p)).2 = p.2

omit [DecidableEq Z] in
theorem intersection :
    leftWins pairs state read ∩ rightWins pairs state read = both pairs state read := by
  ext p
  simp [leftWins, rightWins, both, Prod.ext_iff, and_assoc, and_left_comm, and_comm]

/-- With d distinguishable continuations, at most n+d out of the 2n
individual requests can be answered correctly. -/
theorem individual :
    (leftWins pairs state read).card + (rightWins pairs state read).card ≤
      pairs.card + diversity pairs state read := by
  rw [← Finset.card_union_add_card_inter, intersection]
  exact Nat.add_le_add (Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset _ pairs) (Finset.filter_subset _ pairs)))
    (observations pairs state read).1

omit [DecidableEq W] in
/-- Under perfect selection the states are all distinguishable
on the given panel, irrespective of how those states were learned. -/
theorem perfect (ok : ∀ p ∈ pairs, read (state p) = p) :
    (pairs.image state).card = pairs.card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq same
  exact (ok p hp).symm.trans ((congrArg read same).trans (ok q hq))

omit [DecidableEq W] in
theorem all_orders (words : Finset W)
    (ok : ∀ p ∈ words.offDiag, read (state p) = p) :
    (words.offDiag.image state).card = words.card * words.card - words.card := by
  rw [perfect _ state read ok, Finset.offDiag_card]

omit [DecidableEq W] in
theorem sixty (words : Finset W) (n : words.card = 60)
    (ok : ∀ p ∈ words.offDiag, read (state p) = p) :
    (words.offDiag.image state).card = 3540 := by
  rw [all_orders state read words ok, n]

omit [DecidableEq W] in
/-- After an early cue, the task alone places no quadratic requirement
on the final state. This abstract witness makes no training claim. -/
theorem early_witness (words : Finset W) :
    ∃ code : Bool → W × W → W, ∀ cue, ∀ p ∈ words.offDiag,
      code cue p ∈ words ∧ code cue p = (if cue then p.2 else p.1) := by
  refine ⟨fun cue p => if cue then p.2 else p.1, ?_⟩
  intro cue p hp
  obtain ⟨a,b,_⟩ := Finset.mem_offDiag.mp hp
  cases cue <;> simp [a,b]

end NERVA.Token.LateSelection
