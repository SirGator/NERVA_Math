import Token.Memory.ContextualGeneration
import Token.Memory.SignalDelay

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

/-! ## Applying the port latency to a complete four-query group -/

open NERVA.Development.RelayPaths NERVA.Dynamics.SignalDelay DirectPorts

section Latency

variable {V N H S : Type}
omit [DecidableEq Z]

omit [DecidableEq W] in
/-- Under a two-tick deadline, success on both requests in one
orientation forces both target words to start with the same letter. -/
theorem first_letters (w : Wiring V N) {E : Edges N}
    (hidden : ∀ a b, ¬ E (w.port (.inl a)) (w.port (.inr b)))
    {x y : ℕ → N → X} {h g : ℕ → N → H} {s r : ℕ → N → N → S}
    (m : Coupled E x y h g s r)
    (drive : ∀ d i, x d i ≠ y d i → ∃ a : V, i = w.port (.inl a))
    {t : ℕ} (early : t ≤ 2) (choose : (V → H) → V)
    (first : W → V) (p : W × W)
    (left : choose (fun b => h t (w.port (.inr b))) = first p.1)
    (right : choose (fun b => g t (w.port (.inr b))) = first p.2) :
    first p.1 = first p.2 := by
  rw [← left, ← right]
  exact congrArg choose (funext fun b => w.early_equal hidden m drive early b)

/-- One representative per successfully solved unordered pair. Both
orientations must have answered *both* requests correctly. -/
theorem group_bound (groups : Finset (W × W))
    (unique : Disjoint groups (groups.image Prod.swap))
    (complete : groups ∪ groups.image Prod.swap ⊆ both pairs state read) :
    2 * groups.card ≤ (both pairs state read).card := by
  have h := Finset.card_le_card complete
  rw [Finset.card_union_of_disjoint unique,
    Finset.card_image_of_injective _ Prod.swap_injective, ← two_mul] at h
  exact h

/-- This upper bound also handles unbalanced panels. Only words with
a common initial can be fully solved when the cue cannot propagate. -/
theorem shared_initial [DecidableEq V] (words : Finset W) (letters : Finset V)
    (first : W → V) (covered : ∀ u ∈ words, first u ∈ letters)
    (agree : ∀ p ∈ both words.offDiag state read, first p.1 = first p.2) :
    (both words.offDiag state read).card ≤
      ∑ a ∈ letters, (words.filter (fun u => first u = a)).offDiag.card := by
  let bucket := fun a => (words.filter (fun u => first u = a)).offDiag
  have sub : both words.offDiag state read ⊆ letters.biUnion bucket := by
    intro p hp
    obtain ⟨hl,hr,ne⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_biUnion.mpr ⟨first p.1, covered _ hl, Finset.mem_offDiag.mpr
      ⟨Finset.mem_filter.mpr ⟨hl,rfl⟩, Finset.mem_filter.mpr ⟨hr,(agree p hp).symm⟩, ne⟩⟩
  exact (Finset.card_le_card sub).trans Finset.card_biUnion_le

theorem six_by_ten [DecidableEq V] (words : Finset W) (letters : Finset V)
    (first : W → V) (covered : ∀ u ∈ words, first u ∈ letters)
    (six : letters.card = 6)
    (ten : ∀ a ∈ letters, (words.filter (fun u => first u = a)).card = 10)
    (agree : ∀ p ∈ both words.offDiag state read, first p.1 = first p.2)
    (groups : Finset (W × W)) (unique : Disjoint groups (groups.image Prod.swap))
    (complete : groups ∪ groups.image Prod.swap ⊆ both words.offDiag state read) :
    groups.card ≤ 270 := by
  have bound := (group_bound _ state read groups unique complete).trans
    (shared_initial state read words letters first covered agree)
  have size (a) (ha : a ∈ letters) :
      (words.filter (fun u => first u = a)).offDiag.card = 90 := by
    rw [Finset.offDiag_card, ten a ha]
  rw [Finset.sum_congr rfl size, Finset.sum_const, six, smul_eq_mul] at bound
  omega

end Latency

end NERVA.Token.LateSelection
