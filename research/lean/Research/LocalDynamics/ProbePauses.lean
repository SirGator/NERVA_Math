module

public import Research.LocalDynamics.EndogenousProbe

@[expose] public section

/-! E-37. A delayed inhibitory copy creates pauses during an open probe.
The contacts compare response counts across four actions and four pauses. -/
namespace Research.LocalDynamics.ProbePauses

open EndogenousProbe (bit motorDrive)

/-- In units of a quarter threshold, the delayed copy removes three. -/
def fires (context x y delayedCopy : Bool) : Bool :=
  decide (4 ≤ motorDrive context x y - 3 * bit delayedCopy)

theorem fires_iff (context x y delayedCopy : Bool) :
    fires context x y delayedCopy = true ↔
      context = true ∧ x = y ∧ delayedCopy = false := by
  cases context <;> cases x <;> cases y <;> cases delayedCopy <;> decide

/-- The two most recent motor spikes for an open context, initially at rest.
The feedback selects either the older or the newer spike. -/
def history (lagTwo : Bool) : ℕ → Bool × Bool
  | 0 => (false, false)
  | n + 1 =>
    let prev := history lagTwo n
    (prev.2, fires true false false (if lagTwo then prev.1 else prev.2))

def action (lagTwo : Bool) (n : ℕ) : Bool := (history lagTwo (n + 1)).2

theorem delayed_inhibition (lagTwo : Bool) (n : ℕ) :
    action lagTwo (n + if lagTwo then 2 else 1) = !(action lagTwo n) := by
  have inv (x : Bool) : fires true false false x = !x := by cases x <;> decide
  cases lagTwo <;> simp [action, history, inv]

abbrev Slots := Finset (Fin 8)

def actions (lagTwo : Bool) : Slots :=
  Finset.univ.filter (fun i => action lagTwo i.val)

theorem action_patterns :
    actions true = {0, 1, 4, 5} ∧ actions false = {0, 2, 4, 6} := by decide

theorem balanced (lagTwo : Bool) : (actions lagTwo).card = 4 := by
  cases lagTwo <;> decide

/-- An active response counts only if it is unambiguous. During pauses
even a simultaneous response at both targets counts against the contact. -/
def hits (motor own other : Slots) : Slots := motor ∩ (own \ other)

def score (motor own other : Slots) : ℤ :=
  ((hits motor own other).card : ℤ) - (own \ motor).card

def confirms (motor own other : Slots) : Prop :=
  motor.card = 4 ∧ 3 ≤ score motor own other

/-- The single-channel score equals the number of probes minus the
number of misses and unsolicited responses. -/
theorem single_channel_iff {motor : Slots} (balancedMotor : motor.card = 4) (own : Slots) :
    confirms motor own ∅ ↔ (motor \ own).card + (own \ motor).card ≤ 1 := by
  simp only [confirms, balancedMotor, true_and, score, hits, Finset.sdiff_empty]
  have partition := Finset.card_sdiff_add_card_inter motor own
  omega

/-- With equal spike counts, each missed probe implies a compensating
spike during a pause. No such pair fits the one-error tolerance. -/
theorem matched_frequency_iff {motor own : Slots}
    (balancedMotor : motor.card = 4) (matched : own.card = 4) :
    confirms motor own ∅ ↔ motor = own := by
  rw [single_channel_iff balancedMotor]
  constructor
  · intro bound
    have a := Finset.card_sdiff_add_card_inter motor own
    have b := Finset.card_sdiff_add_card_inter own motor
    rw [Finset.inter_comm] at b
    have empty : (motor \ own).card = 0 := by omega
    exact Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp empty)) (by omega)
  · rintro rfl
    simp

/-- Of the seventy equal-frequency patterns only the exact motor pattern
passes. An indirect return locked to those same actions passes as well. -/
theorem matched_patterns {motor : Slots} (balancedMotor : motor.card = 4) :
    let patterns := (Finset.univ : Slots).powersetCard 4
    patterns.card = 70 ∧ ∀ own ∈ patterns, confirms motor own ∅ ↔ motor = own := by
  constructor
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  · intro own h
    exact matched_frequency_iff balancedMotor (Finset.mem_powersetCard.mp h).2

theorem locked_return_confirms {motor : Slots} (balancedMotor : motor.card = 4) :
    confirms motor motor ∅ :=
  (matched_frequency_iff balancedMotor balancedMotor).mpr rfl

private theorem difference_bound (a b c : Slots) :
    (a \ c).card ≤ (a \ b).card + (b \ c).card := by
  have cover : a \ c ⊆ (a \ b) ∪ (b \ c) := by
    intro i hi
    obtain ⟨ha, hc⟩ := Finset.mem_sdiff.mp hi
    by_cases hb : i ∈ b
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hb, hc⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨ha, hb⟩))
  exact (Finset.card_le_card cover).trans (Finset.card_union_le _ _)

theorem confirmation_error_bound {motor own other : Slots}
    (accepted : confirms motor own other) :
    (motor \ own).card + (own \ motor).card ≤ 1 := by
  have subset : hits motor own other ⊆ motor ∩ own := by
    intro i hi
    obtain ⟨hm, ho⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨hm, (Finset.mem_sdiff.mp ho).1⟩
  have upper := Finset.card_le_card subset
  obtain ⟨size, lower⟩ := accepted
  unfold score at lower
  have partition := Finset.card_sdiff_add_card_inter motor own
  omega

/-- A fixed response stream can pass two schedules only if their action
patterns differ at most twice. The rival channel may vary arbitrarily. -/
theorem common_return_bound {a b own otherA otherB : Slots}
    (first : confirms a own otherA) (second : confirms b own otherB) :
    (a \ b).card + (b \ a).card ≤ 2 := by
  have h₁ := confirmation_error_bound first
  have h₂ := confirmation_error_bound second
  have ab := difference_bound a own b
  have ba := difference_bound b own a
  omega

theorem rhythms_exclude_common_return (own otherA otherB : Slots) :
    ¬(confirms (actions true) own otherA ∧ confirms (actions false) own otherB) := by
  rintro ⟨first, second⟩
  have bound := common_return_bound first second
  have distance : (actions true \ actions false).card +
      (actions false \ actions true).card = 4 := by decide
  omega

/-- Constant stimulation passes an action-only threshold of three but has
zero contrast once the four pauses are included. -/
theorem tonic_control {motor : Slots} (balancedMotor : motor.card = 4) :
    3 ≤ (hits motor Finset.univ ∅).card ∧ score motor Finset.univ ∅ = 0 ∧
      ¬confirms motor Finset.univ ∅ := by
  have pauses : (Finset.univ \ motor).card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, balancedMotor]
  simp [confirms, score, hits, balancedMotor, pauses]

/-- Even with arbitrary double responses the two contacts cannot both
reach the threshold. Only unique active responses contribute to hits. -/
theorem unique_confirmation (motor x y : Slots) :
    ¬(confirms motor x y ∧ confirms motor y x) := by
  have separate : Disjoint (hits motor x y) (hits motor y x) := by
    refine Finset.disjoint_left.mpr ?_
    intro i left right
    simp only [hits, Finset.mem_inter, Finset.mem_sdiff] at left right
    exact left.2.2 right.2.1
  have cover : hits motor x y ∪ hits motor y x ⊆ motor :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have bound := Finset.card_le_card cover
  rw [Finset.card_union_of_disjoint separate] at bound
  rintro ⟨⟨size, left⟩, _, right⟩
  unfold score at left right
  omega

end Research.LocalDynamics.ProbePauses
