module

public import Research.Scaling.Feedback

@[expose] public section

/-! LR-0084. Coverage is conditional on the local choice dynamics and
availability of actions. No reward or task target enters this model. -/
namespace Research.LocalDynamics.Exploration
open Finset

variable {A : Type*} [DecidableEq A]

def visited (choose : ℕ → A) (n : ℕ) := (range n).image choose

theorem update (choose : ℕ → A) (n : ℕ) :
    visited choose (n+1) = insert (choose n) (visited choose n) := by
  simp [visited,range_add_one]

theorem one_more {choose : ℕ → A} {n : ℕ} (fresh : choose n ∉ visited choose n) :
    (visited choose (n+1)).card = (visited choose n).card+1 := by
  rw [update,card_insert_of_notMem fresh]

/-- The state predicates are assumptions on observable choices. The rule
does not take the experimental set of visited actions as an input. -/
theorem unseen {choose : ℕ → A} {score : A → ℝ} {n : ℕ}
    (highest : ∀ a, score a ≤ score (choose n))
    (available : ∃ a, a ∉ visited choose n)
    (margin : ∀ a ∉ visited choose n, ∀ b ∈ visited choose n, score b < score a) :
    choose n ∉ visited choose n := by
  obtain ⟨a,new⟩ := available
  exact fun old => (margin a new _ old).not_ge (highest a)

theorem coverage [Fintype A] (choose : ℕ → A)
    (fresh : ∀ n < Fintype.card A, choose n ∉ visited choose n) :
    visited choose (Fintype.card A) = univ := by
  have size (n : ℕ) (valid : n ≤ Fintype.card A) : (visited choose n).card = n := by
    induction n with
    | zero => simp [visited]
    | succ n ih =>
      rw [one_more (fresh n valid),ih (by omega)]
  exact eq_of_subset_of_card_le (subset_univ _) (by simp [size])

theorem coverage_of_margin [Fintype A] (choose : ℕ → A) (score : ℕ → A → ℝ)
    (best : ∀ n a, score n a ≤ score n (choose n))
    (priority : ∀ n < Fintype.card A, ∀ a ∉ visited choose n,
      ∀ b ∈ visited choose n, score n b < score n a) :
    visited choose (Fintype.card A) = univ := by
  apply coverage
  intro n hn
  apply unseen (best n) _ (priority n hn)
  by_contra! all
  have eq : visited choose n = univ := eq_univ_of_forall all
  have bound : (visited choose n).card ≤ n := by
    simpa [visited] using (card_image_le (f := choose) (s := range n))
  rw [eq,card_univ] at bound
  omega

omit [DecidableEq A] in
theorem novelty_margin {raw habit : A → ℝ} {a b : A} (lead : raw b - raw a < habit b - habit a) :
    raw b - habit b < raw a - habit a := by linarith

/-- A changing consequence of a single repeated action can dominate a
novelty score while the other actuator is never tested. -/
theorem distraction :
    ∃ (choose : ℕ → Bool) (effect : ℕ → Bool → ℕ),
      (∀ n, effect n (choose n) ≠ effect (n+1) (choose n)) ∧
      (∀ n, effect n false = effect (n+1) false) ∧
      (∀ n, false ∉ visited choose n) := by
  refine ⟨fun _ => true,fun n a => if a then n else 0,?_,?_,?_⟩
  · simp
  · simp
  · simp [visited]

/-- The step bound could be justified by a lower conditional probability
of visiting one action. It is not inferred from a marginal frequency. -/
theorem miss_bound (miss : ℕ → ℝ) {p : ℝ} (upper : p ≤ 1) (start : miss 0 = 1)
    (conditional : ∀ n, miss (n+1) ≤ (1-p)*miss n) (n : ℕ) :
    miss n ≤ (1-p)^n := by
  simpa [start] using Scaling.Feedback.geometric miss (1-p) (sub_nonneg.mpr upper) conditional n

end Research.LocalDynamics.Exploration
