module

public import Research.LocalDynamics.ProbePauses

@[expose] public section

/-! E-38. An open motor can change its inhibitory delay between two
balanced blocks. The two contacts pool their scores separately. -/
namespace Research.LocalDynamics.ProbeSwitch

open ProbePauses (Slots hits score actions balanced)

/-- The motor can count unambiguous active responses without choosing
which of the two targets caused each response. -/
def returns (motor x y : Slots) : ℕ :=
  (hits motor x y).card + (hits motor y x).card

def nextLag (lagTwo : Bool) (x y : Slots) : Bool :=
  if 3 ≤ returns (actions lagTwo) x y then !lagTwo else lagTwo

theorem swap_targets (lagTwo : Bool) (x y : Slots) :
    nextLag lagTwo x y = nextLag lagTwo y x := by
  unfold nextLag returns
  rw [Nat.add_comm (hits (actions lagTwo) x y).card]

/-- First and second observations of the same contact. -/
def pooled (lagTwo : Bool) (x y x' y' : Slots) : ℤ :=
  score (actions lagTwo) x y + score (actions (nextLag lagTwo x y)) x' y'

def confirms (lagTwo : Bool) (x y x' y' : Slots) : Prop :=
  5 ≤ pooled lagTwo x y x' y'

/-- Every unique hit from the first rhythm that falls outside the second
rhythm is necessarily a pause hit there if the target stream repeats. -/
private theorem covered_hits (a b own other : Slots) :
    (hits a own other).card ≤ (a ∩ b).card + (own \ b).card := by
  have cover : hits a own other ⊆ (a ∩ b) ∪ (own \ b) := by
    intro i hi
    obtain ⟨ha, ho⟩ := Finset.mem_inter.mp hi
    by_cases hb : i ∈ b
    · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨ha, hb⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ho).1, hb⟩))
  exact (Finset.card_le_card cover).trans (Finset.card_union_le _ _)

/-- The rhythms share only two actions. A repeated target stream can earn
at most four points after the switch, even with a changing rival. -/
theorem switched_bound (lagTwo : Bool) (own other other' : Slots) :
    score (actions lagTwo) own other + score (actions (!lagTwo)) own other' ≤ 4 := by
  have left := covered_hits (actions lagTwo) (actions (!lagTwo)) own other
  have right := covered_hits (actions (!lagTwo)) (actions lagTwo) own other'
  rw [Finset.inter_comm] at right
  have overlap : (actions lagTwo ∩ actions (!lagTwo)).card = 2 := by
    cases lagTwo <;> decide
  unfold score
  omega

/-- If the motor stays on its original rhythm it observed at most two
unique returns. Repeating both channels then earns at most two per block. -/
theorem repeated_bound (lagTwo : Bool) (own other : Slots) :
    pooled lagTwo own other own other ≤ 4 := by
  unfold pooled nextLag
  split
  · exact switched_bound lagTwo own other other
  · rename_i few
    unfold returns at few
    unfold score
    omega

theorem repeated_rejected (lagTwo : Bool) (own other : Slots) :
    ¬confirms lagTwo own other own other := by
  exact not_le.mpr (lt_of_le_of_lt (repeated_bound lagTwo own other) (by decide))

/-- The bound is attained by replaying the first motor pattern.
A threshold of four would accept this replay in either direction. -/
theorem threshold_tight (lagTwo : Bool) :
    pooled lagTwo (actions lagTwo) ∅ (actions lagTwo) ∅ = 4 := by
  cases lagTwo <;> decide

/-- A return following the motor in both blocks is accepted, regardless
of whether that return travelled via a relay or a direct edge. -/
theorem locked_return (lagTwo : Bool) :
    nextLag lagTwo (actions lagTwo) ∅ = (!lagTwo) ∧
    pooled lagTwo (actions lagTwo) ∅ (actions (!lagTwo)) ∅ = 8 ∧
    confirms lagTwo (actions lagTwo) ∅ (actions (!lagTwo)) ∅ := by
  unfold confirms
  cases lagTwo <;> decide

/-- A repeated target alone is insufficient for unconditional rejection.
Two double hits suppress the switch, then the rival disappears. -/
theorem changing_rival_alias :
    nextLag true (actions true) {0, 1} = true ∧
    pooled true (actions true) {0, 1} (actions true) ∅ = 6 ∧
    confirms true (actions true) {0, 1} (actions true) ∅ := by
  unfold confirms
  decide

private theorem score_budget (lagTwo : Bool) (x y : Slots) :
    score (actions lagTwo) x y + score (actions lagTwo) y x ≤ 4 := by
  let a := actions lagTwo
  have separate : Disjoint (hits a x y) (hits a y x) := by
    refine Finset.disjoint_left.mpr ?_
    intro i left right
    simp only [hits, Finset.mem_inter, Finset.mem_sdiff] at left right
    exact left.2.2 right.2.1
  have cover : hits a x y ∪ hits a y x ⊆ a :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have bound := Finset.card_le_card cover
  rw [Finset.card_union_of_disjoint separate] at bound
  unfold a at bound
  rw [balanced] at bound
  unfold score
  omega

/-- The same rhythm change applies to both contacts. No two scores can
each reach five across eight motor spikes. -/
theorem unique_confirmation (lagTwo : Bool) (x y x' y' : Slots) :
    ¬(confirms lagTwo x y x' y' ∧ confirms lagTwo y x y' x') := by
  rintro ⟨first, second⟩
  unfold confirms pooled at first second
  rw [swap_targets lagTwo y x] at second
  have a := score_budget lagTwo x y
  have b := score_budget (nextLag lagTwo x y) x' y'
  omega

namespace AnyResponse

/-- H fires once for a single or double response. Only the decision to
change the rhythm uses this count. A double response earns no hit. -/
def nextLag (lagTwo : Bool) (x y : Slots) : Bool :=
  if 3 ≤ (actions lagTwo ∩ (x ∪ y)).card then !lagTwo else lagTwo

def pooled (lagTwo : Bool) (x y x' y' : Slots) : ℤ :=
  score (actions lagTwo) x y + score (actions (nextLag lagTwo x y)) x' y'

def confirms (lagTwo : Bool) (x y x' y' : Slots) : Prop :=
  5 ≤ pooled lagTwo x y x' y'

/-- For a fixed target and motor pattern, even a different rival in
the second block cannot yield more hits than the initial H count. -/
private theorem hits_bounded (motor own other rival : Slots) :
    (hits motor own rival).card ≤ (motor ∩ (own ∪ other)).card := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hm, ho⟩ := Finset.mem_inter.mp hi
  exact Finset.mem_inter.mpr ⟨hm, Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mp ho).1)⟩

/-- If the motor stays, H saw at most two active responses, counting
double hits as well. If it switches, the overlap bound applies. -/
theorem repeated_bound (lagTwo : Bool) (own other other' : Slots) :
    pooled lagTwo own other own other' ≤ 4 := by
  unfold pooled nextLag
  split
  · exact switched_bound lagTwo own other other'
  · have a := hits_bounded (actions lagTwo) own other other
    have b := hits_bounded (actions lagTwo) own other other'
    unfold score
    omega

theorem repeated_rejected (lagTwo : Bool) (own other other' : Slots) :
    ¬confirms lagTwo own other own other' :=
  not_le.mpr (lt_of_le_of_lt (repeated_bound lagTwo own other other') (by decide))

theorem changing_rival_rejected :
    nextLag true (actions true) {0, 1} = false ∧
    pooled true (actions true) {0, 1} (actions true) ∅ = 2 := by decide

theorem threshold_tight (lagTwo : Bool) :
    pooled lagTwo (actions lagTwo) ∅ (actions lagTwo) ∅ = 4 := by
  cases lagTwo <;> decide

theorem locked_return (lagTwo : Bool) :
    nextLag lagTwo (actions lagTwo) ∅ = (!lagTwo) ∧
    pooled lagTwo (actions lagTwo) ∅ (actions (!lagTwo)) ∅ = 8 ∧
    confirms lagTwo (actions lagTwo) ∅ (actions (!lagTwo)) ∅ := by
  unfold confirms
  cases lagTwo <;> decide

theorem unique_confirmation (lagTwo : Bool) (x y x' y' : Slots) :
    ¬(confirms lagTwo x y x' y' ∧ confirms lagTwo y x y' x') := by
  have swap : nextLag lagTwo y x = nextLag lagTwo x y := by
    unfold nextLag
    rw [Finset.union_comm y x]
  rintro ⟨first, second⟩
  unfold confirms pooled at first second
  rw [swap] at second
  have a := score_budget lagTwo x y
  have b := score_budget (nextLag lagTwo x y) x' y'
  omega

end AnyResponse

end Research.LocalDynamics.ProbeSwitch
