module

public import Research.Conditioning.Recurrence
public import Research.LocalDynamics.Exploration

@[expose] public section

/-! LR-0087. An optional coverage criterion, computed by the observer.
The property of selecting a fresh outcome every k steps is a hypothesis
to test, never a set of visited identifiers supplied to the tissue. -/
namespace Research.Conditioning.Explore
open Finset Recurrence LocalDynamics.Exploration

variable {A : Type*} {z : ℕ → A} {n p : ℕ}

theorem seen_in_period (cycle : repeats z n p) (t : ℕ) :
    ∃ i < p, z (n+t) = z (n+i) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases inCycle : t < p
    · exact ⟨t,inCycle,rfl⟩
    · have hp := cycle.1
      obtain ⟨i,hi,eq⟩ := ih (t-p) (by omega)
      exact ⟨i,hi,by rw [show n+t = n+(t-p)+p by omega,cycle.2,eq]⟩

theorem coverage_ceiling [DecidableEq A] (cycle : repeats z n p) (ticks : ℕ) :
    (visited (fun i => z (n+i)) ticks).card ≤ p := by
  have sub : visited (fun i => z (n+i)) ticks ⊆ visited (fun i => z (n+i)) p := by
    intro x h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,eq⟩ := seen_in_period cycle t
    exact mem_image.mpr ⟨i,mem_range.mpr hi,eq.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)

theorem alternating_trap :
    ∃ choose : ℕ → ℕ, (∀ t, choose (t+1) ≠ choose t) ∧
      repeats choose 0 2 ∧ (∀ t, choose t ≠ 2) := by
  refine ⟨fun i => i%2,fun _ => ?_,⟨by decide,fun _ => ?_⟩,fun _ => ?_⟩ <;> dsimp <;> omega

theorem outcome_collapse :
    ∃ (choose : ℕ → Bool) (outcome : Bool → ℕ), visited choose 2 = univ ∧
      (visited (outcome ∘ choose) 2).card = 1 :=
  ⟨fun i => decide (i = 1),fun _ => 0,by decide⟩

/-- Results already reached cannot disappear from the cumulative set.
This statement deliberately makes no claim of later recall. -/
theorem cumulative [DecidableEq A] {a b : ℕ} (order : a ≤ b) :
    visited z a ⊆ visited z b := image_mono z (range_mono order)

theorem blocks_cover [Fintype A] [DecidableEq A] (z : ℕ → A) (k : ℕ)
    (advance : ∀ i < Fintype.card A, visited z (i*k) ≠ univ →
      ∃ j < (i+1)*k, z j ∉ visited z (i*k)) :
    visited z (Fintype.card A*k) = univ := by
  have bound (i : ℕ) (h : i ≤ Fintype.card A) : i ≤ (visited z (i*k)).card := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases done : visited z (i*k) = univ
      · have sub : visited z (i*k) ⊆ visited z ((i+1)*k) :=
          cumulative (Nat.mul_le_mul_right _ (by omega))
        rw [done] at sub
        simpa [eq_of_subset_of_card_le (subset_univ _) (card_le_card sub)] using h
      · obtain ⟨j,hj,new⟩ := advance i h done
        have growth : visited z (i*k) ⊂ visited z ((i+1)*k) :=
          ⟨cumulative (Nat.mul_le_mul_right _ (by omega)),
            fun rev => new (rev (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))⟩
        exact lt_of_le_of_lt (ih (by omega)) (card_lt_card growth)
  exact eq_of_subset_of_card_le (subset_univ _) (by simpa using bound _ le_rfl)

/-- Cumulative coverage can be perfect while the tail never chooses
one of the original alternatives again. -/
theorem forgotten_after_coverage :
    ∃ choose : ℕ → Bool, visited choose 2 = univ ∧ ∀ t, choose (t+1) = false :=
  ⟨fun i => decide (i=0),by decide,by simp⟩

/-- These two histories have identical one-time marginals over the
two starting seeds, yet one repeats forever and misses an action. -/
theorem marginal_trap :
    ∃ stay alternate : Bool → ℕ → Bool, (∀ t, stay true t ≠ stay false t) ∧
      (∀ t, alternate true t ≠ alternate false t) ∧
      (∀ s, visited (alternate s) 2 = univ) ∧ (∀ t, true ∉ visited (stay false) t) := by
  refine ⟨fun s _ => s,fun s i => if i = 0 then s else !s,by simp,?_,by decide,?_⟩
  · intro t
    by_cases h : t = 0 <;> simp [h]
  · simp [visited]

end Research.Conditioning.Explore
