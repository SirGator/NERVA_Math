module

public import Research.LocalDynamics.ActiveProbe
public import Research.LocalDynamics.ActiveDisagreement

@[expose] public section

/-! E-31 guarantees that maximizing disagreement identifies the path within
two probes when the response is observed at all three times. -/
namespace Research.LocalDynamics.ActivePolicy

open ActiveProbe
open ActiveDisagreement

/-- The outcome of a probe is the entire three-bit response. -/
def prediction (action : Action) (hypothesis : Hypothesis) : Fin 3 → Bool :=
  response hypothesis action

def gainFor (candidates : Finset Hypothesis) (action : Action) : ℕ :=
  gain candidates (prediction action)

def MaximalGain (candidates : Finset Hypothesis) (action : Action) : Prop :=
  ∀ other : Action, gainFor candidates other ≤ gainFor candidates action

/-- Keep candidates whose prediction agrees with the actual response. -/
def after (candidates : Finset Hypothesis) (truth : Hypothesis) (action : Action) :
    Finset Hypothesis :=
  consistent candidates (prediction action) (prediction action truth)

theorem mem_after {candidates : Finset Hypothesis} {truth hypothesis : Hypothesis} {action : Action} :
    hypothesis ∈ after candidates truth action ↔
      hypothesis ∈ candidates ∧ prediction action hypothesis = prediction action truth :=
  Finset.mem_filter

theorem truth_survives {candidates : Finset Hypothesis} {truth : Hypothesis}
    (present : truth ∈ candidates) (action : Action) :
    truth ∈ after candidates truth action :=
  true_candidate_mem (prediction action) present

theorem after_subset (candidates : Finset Hypothesis) (truth : Hypothesis) (action : Action) :
    after candidates truth action ⊆ candidates :=
  fun _ member => (mem_after.mp member).1

theorem rest_gain_zero (candidates : Finset Hypothesis) : gainFor candidates none = 0 := by
  apply (gain_eq_zero_iff candidates (prediction none)).mpr
  intro first _ second _
  exact passive_responses_equal first second

theorem prior_action_gain_zero (candidates : Finset Hypothesis)
    (truth : Hypothesis) (action : Action) :
    gainFor (after candidates truth action) action = 0 := by
  apply (gain_eq_zero_iff (after candidates truth action) (prediction action)).mpr
  intro first hf second hs
  exact ((mem_after.mp hf).2).trans ((mem_after.mp hs).2).symm

theorem an_active_port_splits {candidates : Finset Hypothesis} (ambiguous : 1 < candidates.card) :
    ∃ port : Bool, 0 < gainFor candidates (some port) := by
  obtain ⟨first, hf, second, hs, distinct⟩ := Finset.one_lt_card.mp ambiguous
  by_contra! noPort
  have eqFalse : prediction (some false) first = prediction (some false) second :=
    (gain_eq_zero_iff candidates (prediction (some false))).mp
      (Nat.eq_zero_of_le_zero (noPort false)) first hf second hs
  have eqTrue : prediction (some true) first = prediction (some true) second :=
    (gain_eq_zero_iff candidates (prediction (some true))).mp
      (Nat.eq_zero_of_le_zero (noPort true)) first hf second hs
  exact distinct
    (distinct_port_probes_injective (firstPort := false) (secondPort := true) (by decide)
      (Prod.ext eqFalse eqTrue))

theorem exists_maximal_gain (candidates : Finset Hypothesis) :
    ∃ action : Action, MaximalGain candidates action := by
  have available : (Finset.univ : Finset Action).Nonempty := ⟨none, Finset.mem_univ _⟩
  obtain ⟨action, _, maximum⟩ :=
    exists_gain_maximizer candidates prediction Finset.univ available
  exact ⟨action, fun other => maximum other (Finset.mem_univ _)⟩

theorem maximal_gain_positive {candidates : Finset Hypothesis} {action : Action}
    (ambiguous : 1 < candidates.card) (maximum : MaximalGain candidates action) :
    0 < gainFor candidates action := by
  obtain ⟨port, positive⟩ := an_active_port_splits ambiguous
  exact positive.trans_le (maximum (some port))

theorem maximal_gain_uses_port {candidates : Finset Hypothesis} {action : Action}
    (ambiguous : 1 < candidates.card) (maximum : MaximalGain candidates action) :
    ∃ port, action = some port := by
  cases action with
  | none =>
      have positive := maximal_gain_positive ambiguous maximum
      rw [rest_gain_zero] at positive
      exact False.elim (Nat.lt_irrefl _ positive)
  | some port => exact ⟨port, rfl⟩

theorem after_singleton (truth : Hypothesis) (action : Action) :
    after {truth} truth action = {truth} := by
  ext hypothesis
  simp only [mem_after, Finset.mem_singleton]
  exact ⟨And.left, fun equal => ⟨equal, congrArg (prediction action) equal⟩⟩

theorem singleton_gain_zero (truth : Hypothesis) (action : Action) :
    gainFor {truth} action = 0 := by
  apply (gain_eq_zero_iff {truth} (prediction action)).mpr
  intro first hf second hs
  rw [Finset.mem_singleton.mp hf, Finset.mem_singleton.mp hs]

theorem two_distinct_ports_identify {candidates : Finset Hypothesis} {truth : Hypothesis}
    (present : truth ∈ candidates) {firstPort secondPort : Bool} (different : firstPort ≠ secondPort) :
    after (after candidates truth (some firstPort)) truth (some secondPort) = {truth} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨truth_survives (truth_survives present _) _, ?_⟩
  intro hypothesis observed
  have second := mem_after.mp observed
  have first := mem_after.mp second.1
  exact distinct_port_probes_injective different (Prod.ext first.2 second.2)

/-- Any tie-breaking between gain maximizers succeeds within two actions.
After identification, another observation leaves the unique candidate in
place. The maximization assumptions apply only while there is ambiguity. -/
theorem two_maximizing_probes_identify {candidates : Finset Hypothesis} {truth : Hypothesis}
    (present : truth ∈ candidates) {first second : Action}
    (firstMaximum : 1 < candidates.card → MaximalGain candidates first)
    (secondMaximum : 1 < (after candidates truth first).card →
      MaximalGain (after candidates truth first) second) :
    after (after candidates truth first) truth second = {truth} := by
  by_cases stillAmbiguous : 1 < (after candidates truth first).card
  · have initiallyAmbiguous := stillAmbiguous.trans_le
      (Finset.card_le_card (after_subset candidates truth first))
    obtain ⟨firstPort, firstActive⟩ := maximal_gain_uses_port initiallyAmbiguous
      (firstMaximum initiallyAmbiguous)
    obtain ⟨secondPort, secondActive⟩ := maximal_gain_uses_port stillAmbiguous
      (secondMaximum stillAmbiguous)
    have different : firstPort ≠ secondPort := by
      intro equal
      have sameAction : second = first := secondActive.trans ((congrArg some equal).symm.trans firstActive.symm)
      have positive := maximal_gain_positive stillAmbiguous (secondMaximum stillAmbiguous)
      rw [sameAction, prior_action_gain_zero] at positive
      exact Nat.lt_irrefl _ positive
    rw [firstActive, secondActive]
    exact two_distinct_ports_identify present different
  · have unique : after candidates truth first = {truth} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨truth_survives present first, fun hypothesis member =>
          Finset.card_le_one_iff.mp (Nat.le_of_not_gt stillAmbiguous)
            member (truth_survives present first)⟩
    rw [unique, after_singleton]

theorem full_panel_rest_gain : gainFor Finset.univ none = 0 := rest_gain_zero _

theorem full_panel_active_gain (port : Bool) : gainFor Finset.univ (some port) = 30 := by
  cases port <;> decide

end Research.LocalDynamics.ActivePolicy
