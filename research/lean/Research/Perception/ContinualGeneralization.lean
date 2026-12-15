module

public import Mathlib

@[expose] public section

/-! LR-0073. Paired retention and the extra premise needed to transfer learned steps. -/
namespace Research.Perception.ContinualGeneralization

open Finset
variable {K : Type*} [DecidableEq K]

theorem retained_sharp (a b population : Finset K)
    (ha : a ⊆ population) (hb : b ⊆ population) :
    a.card + b.card ≤ population.card + (a ∩ b).card := by
  have u := card_le_card (union_subset ha hb)
  have e := card_union_add_card_inter a b
  omega

theorem unchanged_count_complete_loss :
    ∃ a b : Finset ℕ, a.card = 3 ∧ a.card = b.card ∧ (a ∩ b).card = 0 := by
  exact ⟨{0,1,2}, {3,4,5}, by decide⟩

/-- Equal singleton transitions only transfer to a word if the encountered
contexts are covered. Invariance of a set of contexts is sufficient. -/
theorem word_transfer {State Action : Type*} (actual expected : State → Action → State)
    (domain : Set State)
    (learned : ∀ x ∈ domain, ∀ k, actual x k = expected x k)
    (closed : ∀ x ∈ domain, ∀ k, expected x k ∈ domain)
    (word : List Action) (x : State) (hx : x ∈ domain) :
    word.foldl actual x = word.foldl expected x := by
  induction word generalizing x with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.foldl_cons, learned x hx k]
    exact ih _ (closed x hx k)

theorem isolated_skills_do_not_compose :
    ∃ actual expected : ℕ → Bool → ℕ, (∀ k, actual 0 k = expected 0 k) ∧
      [true,false].foldl actual 0 ≠ [true,false].foldl expected 0 := by
  exact ⟨fun _ _ => 1, fun x _ => x + 1, fun _ => rfl, by decide⟩

end Research.Perception.ContinualGeneralization
