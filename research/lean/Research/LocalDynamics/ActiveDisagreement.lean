module

public import Mathlib

@[expose] public section

namespace Research.LocalDynamics.ActiveDisagreement

open scoped BigOperators

variable {Hypothesis Outcome Action : Type*} [DecidableEq Outcome]

/-- The candidates surviving after observing the outcome of an action. -/
def consistent (candidates : Finset Hypothesis) (prediction : Hypothesis → Outcome)
    (outcome : Outcome) : Finset Hypothesis :=
  candidates.filter fun hypothesis => prediction hypothesis = outcome

/-- Count separated ordered pairs, allowing any decidable outcome type. -/
def gain (candidates : Finset Hypothesis) (prediction : Hypothesis → Outcome) : ℕ :=
  ∑ first ∈ candidates, (candidates.filter fun second => prediction second ≠ prediction first).card

theorem gain_eq_product_card (candidates : Finset Hypothesis) (prediction : Hypothesis → Outcome) :
    gain candidates prediction =
      ((candidates ×ˢ candidates).filter fun pair => prediction pair.1 ≠ prediction pair.2).card := by
  simp only [gain, Finset.card_filter, Finset.sum_product, ne_comm]

/-- Summing the size of the complement of each outcome class counts the
same ordered pairs. -/
theorem gain_eq_sum_card_sub (candidates : Finset Hypothesis) (prediction : Hypothesis → Outcome) :
    gain candidates prediction =
      ∑ first ∈ candidates, (candidates.card -
        (consistent candidates prediction (prediction first)).card) := by
  unfold gain
  apply Finset.sum_congr rfl
  intro first _
  have h := Finset.card_filter_add_card_filter_not
    (s := candidates) (fun second => prediction second = prediction first)
  unfold consistent
  exact Nat.eq_sub_of_add_eq (by simpa only [Nat.add_comm] using h)

theorem gain_eq_zero_iff (candidates : Finset Hypothesis) (prediction : Hypothesis → Outcome) :
    gain candidates prediction = 0 ↔
      ∀ first ∈ candidates, ∀ second ∈ candidates, prediction first = prediction second := by
  unfold gain
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro zero first hf second hs
    by_contra unequal
    have mem : second ∈ candidates.filter (fun other => prediction other ≠ prediction first) :=
      Finset.mem_filter.mpr ⟨hs, Ne.symm unequal⟩
    have positive := Finset.card_pos.mpr ⟨second, mem⟩
    have h := zero first hf
    omega
  · intro same first hf
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro second mem
    obtain ⟨hs, unequal⟩ := Finset.mem_filter.mp mem
    exact unequal (same second hs first hf)

theorem true_candidate_mem {candidates : Finset Hypothesis}
    (prediction : Hypothesis → Outcome) {truth : Hypothesis} (htruth : truth ∈ candidates) :
    truth ∈ consistent candidates prediction (prediction truth) :=
  Finset.mem_filter.mpr ⟨htruth, rfl⟩

/-- A positive gain implies that each outcome class is a proper subset.
In particular the class selected by the true outcome shrinks and retains
the true candidate. -/
theorem positive_gain_preserves_and_shrinks {candidates : Finset Hypothesis}
    {prediction : Hypothesis → Outcome} (positive : 0 < gain candidates prediction)
    {truth : Hypothesis} (htruth : truth ∈ candidates) :
    truth ∈ consistent candidates prediction (prediction truth) ∧
      (consistent candidates prediction (prediction truth)).card < candidates.card := by
  refine ⟨true_candidate_mem prediction htruth, Finset.card_lt_card ?_⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro equal
  have same (hypothesis : Hypothesis) (hm : hypothesis ∈ candidates) :
      prediction hypothesis = prediction truth := by
    have survives : hypothesis ∈ consistent candidates prediction (prediction truth) := by
      rwa [equal]
    exact (Finset.mem_filter.mp survives).2
  have zero := (gain_eq_zero_iff candidates prediction).mpr
    (fun first hf second hs => (same first hf).trans (same second hs).symm)
  omega

theorem exists_gain_maximizer (candidates : Finset Hypothesis)
    (prediction : Action → Hypothesis → Outcome) (actions : Finset Action)
    (available : actions.Nonempty) :
    ∃ action ∈ actions, ∀ other ∈ actions,
      gain candidates (prediction other) ≤ gain candidates (prediction action) :=
  Finset.exists_max_image actions (fun action => gain candidates (prediction action)) available

theorem gain_maximizer_preserves_and_shrinks {candidates : Finset Hypothesis}
    {prediction : Action → Hypothesis → Outcome} {actions : Finset Action} {action : Action}
    (maximum : ∀ other ∈ actions,
      gain candidates (prediction other) ≤ gain candidates (prediction action))
    (splits : ∃ other ∈ actions, 0 < gain candidates (prediction other))
    {truth : Hypothesis} (htruth : truth ∈ candidates) :
    truth ∈ consistent candidates (prediction action) (prediction action truth) ∧
      (consistent candidates (prediction action) (prediction action truth)).card < candidates.card := by
  obtain ⟨other, available, positive⟩ := splits
  exact positive_gain_preserves_and_shrinks (positive.trans_le (maximum other available)) htruth

end Research.LocalDynamics.ActiveDisagreement
