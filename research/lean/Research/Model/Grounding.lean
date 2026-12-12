module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public section

/-!
Information limits on identifying a glyph, an action or an effect. All targets
and contexts used for scoring live outside the learner. Equality always concerns
the complete information available for a particular decision.
-/
namespace Research.Grounding

section Perception
variable {World View Answer : Type}

/-- An information criterion, independent of how a decoder might be learned.
A decoder exists exactly when every relevant distinction survives the sensor. -/
theorem identifiable_iff [Nonempty Answer] (see : World → View) (goal : World → Answer) :
    (∃ read : View → Answer, ∀ w, read (see w) = goal w) ↔
      ∀ a b, see a = see b → goal a = goal b := by
  classical
  constructor
  · rintro ⟨read, correct⟩ a b h
    exact (correct a).symm.trans ((congrArg read h).trans (correct b))
  · intro separated
    refine ⟨fun v => if h : ∃ w, see w = v then goal h.choose else Classical.arbitrary _, ?_⟩
    intro w
    have existsWorld : ∃ u, see u = see w := ⟨w, rfl⟩
    simp only [dite_eq_left existsWorld]
    exact separated _ _ existsWorld.choose_spec

/-- An arithmetic mean per tile cannot see a rearrangement inside that tile.
The statement is about this aggregation, not every possible spatial sensor. -/
def meanTile (pixels : List Nat) := pixels.sum / pixels.length

theorem tile_permutation {xs ys : List Nat} (perm : xs.Perm ys) :
    meanTile xs = meanTile ys := by
  unfold meanTile
  rw [perm.sum_eq, perm.length_eq]

end Perception

section Score
open Finset
variable {Trial View Answer Seed : Type} [DecidableEq View] [DecidableEq Answer]
variable (rows : Finset Trial) (see : Trial → View) (goal : Trial → Answer)

/-- Distinct trial indices retain the multiplicity of repeated input/target pairs. -/
def frequency (v : View) (y : Answer) :=
  #(rows.filter fun i => see i = v ∧ goal i = y)

def hits (read : View → Answer) :=
  #(rows.filter fun i => goal i = read (see i))

/-- Sum of the largest target counts within each observed class. The maximum
ranges only over observed answers, so even lists of keys are allowed. -/
def ceiling :=
  ∑ v ∈ rows.image see, rows.sup fun j => frequency rows see goal v (goal j)

theorem split_hits (read : View → Answer) :
    hits rows see goal read =
      ∑ v ∈ rows.image see, frequency rows see goal v (read v) := by
  unfold hits
  rw [card_eq_sum_card_fiberwise (f := see) (t := rows.image see)
      (fun i hi => mem_image_of_mem see (mem_filter.mp hi).1)]
  refine sum_congr rfl fun v _ => ?_
  unfold frequency
  apply congrArg Finset.card
  ext i
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hi, correct⟩, h⟩
    exact ⟨hi, h, h ▸ correct⟩
  · rintro ⟨hi, h, correct⟩
    exact ⟨⟨hi, h.symm ▸ correct⟩, h⟩

theorem hits_le_ceiling (read : View → Answer) :
    hits rows see goal read ≤ ceiling rows see goal := by
  rw [split_hits]
  refine sum_le_sum fun v _ => ?_
  by_cases occurs : ∃ j ∈ rows, goal j = read v
  · obtain ⟨j, hj, hj'⟩ := occurs
    rw [← hj']
    exact le_sup (f := fun i => frequency rows see goal v (goal i)) hj
  · have empty : (rows.filter fun i => see i = v ∧ goal i = read v) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun i hi =>
        occurs ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩
    simp [frequency, empty]

/-- Sharp for unrestricted decoders. This is a retrospective counting bound.
Choosing the maximizer on a test set would leak the labels. -/
theorem ceiling_attained (h : rows.Nonempty) :
    ∃ read : View → Answer, hits rows see goal read = ceiling rows see goal := by
  classical
  choose best _hbest optimal using fun v : View =>
    rows.exists_mem_eq_sup h (fun j => frequency rows see goal v (goal j))
  refine ⟨fun v => goal (best v), ?_⟩
  rw [split_hits]
  exact sum_congr rfl fun v _ => (optimal v).symm

/-- A deterministic downstream projection cannot increase the attainable count. -/
theorem projection_bound {Code : Type} [DecidableEq Code]
    (h : rows.Nonempty) (project : View → Code) :
    ceiling rows (project ∘ see) goal ≤ ceiling rows see goal := by
  obtain ⟨read, exactBound⟩ := ceiling_attained rows (project ∘ see) goal h
  rw [← exactBound]
  exact hits_le_ceiling rows see goal (read ∘ project)

/-- Every fixed seed is tested against every row. Drawing a different seed
depending on the target would provide an extra input. -/
theorem paired_seeds_bound (seeds : Finset Seed) (read : Seed → View → Answer) :
    (∑ seed ∈ seeds, hits rows see goal (read seed)) ≤
      #seeds * ceiling rows see goal := by
  simpa using sum_le_sum (s := seeds)
    (fun seed _ => hits_le_ceiling rows see goal (read seed))

end Score

section Action
variable {Key State View : Type}

/-- An action is a single physical event, possibly a wait. The world returns
the accessible observation after an action history. State includes memory,
plasticity and random bits. The update may keep a copy of the emitted event. -/
def dialogue (step : State → View → State × Key) (initial : State)
    (world : List Key → View) : Nat → State × List Key
  | 0 => (initial, [])
  | n + 1 =>
    let prev := dialogue step initial world n
    let next := step prev.1 (world prev.2)
    (next.1, prev.2 ++ [next.2])

/-- Divergence requires a sensory witness on a prefix actually reached in
both worlds. A hypothetical intervention that the agent never tried does
not supply that witness. -/
theorem prefix_witness (step : State → View → State × Key) (initial : State)
    (a b : List Key → View) (n : Nat)
    (different : dialogue step initial a n ≠ dialogue step initial b n) :
    ∃ t < n, dialogue step initial a t = dialogue step initial b t ∧
      a (dialogue step initial a t).2 ≠ b (dialogue step initial a t).2 := by
  induction n with
  | zero => exact (different rfl).elim
  | succ n ih =>
    by_cases same : dialogue step initial a n = dialogue step initial b n
    · refine ⟨n, Nat.lt_succ_self n, same, fun eq => different ?_⟩
      simp only [dialogue, ← same, eq]
    · obtain ⟨t, h, reached, distinct⟩ := ih same
      exact ⟨t, Nat.lt_succ_of_lt h, reached, distinct⟩

/-- If distinct target sequences are both produced correctly then a difference
must have been sensed before the decision horizon, including earlier feedback. -/
theorem sequence_needs_evidence (step : State → View → State × Key) (initial : State)
    (a b : List Key → View) (n : Nat) (x y : List Key)
    (hx : (dialogue step initial a n).2 = x)
    (hy : (dialogue step initial b n).2 = y) (targets : x ≠ y) :
    ∃ t < n, dialogue step initial a t = dialogue step initial b t ∧
      a (dialogue step initial a t).2 ≠ b (dialogue step initial a t).2 :=
  prefix_witness step initial a b n fun h =>
    targets (hx.symm.trans ((congrArg Prod.snd h).trans hy))

end Action

section Transfer
variable {Query Effect : Type}

/-- Which interventions suffice to determine a quantity within a given class
of candidate worlds? Every pair that disagrees on it must be separated by
at least one observation in the fixed experimental design. -/
theorem intervention_criterion {World Target : Type} [Nonempty Target]
    (answer : World → Query → Effect) (probes : List Query) (goal : World → Target) :
    (∃ read : List Effect → Target, ∀ w, read (probes.map (answer w)) = goal w) ↔
      ∀ a b, goal a ≠ goal b → ∃ q ∈ probes, answer a q ≠ answer b q := by
  classical
  rw [identifiable_iff (fun w => probes.map (answer w)) goal]
  constructor
  · intro separated a b differs
    by_contra same
    apply differs
    apply separated
    exact List.map_congr_left fun q hq => by
      by_contra distinct
      exact same ⟨q, hq, distinct⟩
  · intro witness a b equal
    by_contra distinct
    obtain ⟨q, hq, differs⟩ := witness a b distinct
    exact differs (List.map_inj_left.mp equal q hq)

/-- A query may include the starting context and the exact physical key
prefix. Two unrestricted effect laws can agree on the entire training
history and contradict each other at any untested query. -/
theorem unseen_effect (training : List Query) (q : Query) (unseen : q ∉ training)
    (world : Query → Effect) (other : Effect) (diff : other ≠ world q) :
    ∃ alt : Query → Effect, training.map alt = training.map world ∧ alt q ≠ world q := by
  classical
  refine ⟨fun x => if x = q then other else world x, ?_, by simpa⟩
  apply List.map_congr_left
  intro x hx
  have distinct : x ≠ q := fun same => unseen (same ▸ hx)
  exact ite_eq_right distinct

/-- Even a predictor given every query and every response cannot guarantee
the unseen response for all worlds. Transfer needs additional structure. -/
theorem no_unrestricted_transfer (training : List Query) (q : Query)
    (unseen : q ∉ training) (x y : Effect) (diff : x ≠ y)
    (predict : List (Query × Effect) → Query → Effect) :
    ∃ world : Query → Effect,
      predict (training.zip (training.map world)) q ≠ world q := by
  obtain ⟨alt, same, differs⟩ := unseen_effect training q unseen (fun _ => y) x diff
  by_cases hy : predict (training.zip (training.map fun _ => y)) q = y
  · refine ⟨alt, ?_⟩
    rw [same, hy]
    exact Ne.symm differs
  · exact ⟨fun _ => y, hy⟩

end Transfer
end Research.Grounding
