module

public import Research.Conditioning.Explore

@[expose] public section

/-! LR-0087. Equal-length A and B blocks with complementary gates,
indexed by issued commands. Waiting is recorded separately. -/
namespace Research.Conditioning.Evidence
open Finset

/-- Count a command in A and in B, using a fixed partition into the
A-effective commands and their B-effective complement. -/
theorem complementary {A : Type*} (keys : Finset A) (gate : A → Bool)
    (a b : A → ℕ) :
    (∑ j ∈ keys, if gate j then a j else b j) + (∑ j ∈ keys, if gate j then b j else 0) =
      (∑ j ∈ keys, b j) + (∑ j ∈ keys, if gate j then a j else 0) := by
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> omega

theorem unchanged_histogram {A : Type*} (keys : Finset A) (gate : A → Bool)
    (a b : A → ℕ) (same : ∀ i ∈ keys, a i = b i) (length : ℕ)
    (one : ∑ j ∈ keys, b j ≤ length) :
    ∑ j ∈ keys, (if gate j then a j else b j) ≤ length := by
  apply le_trans _ one
  exact sum_le_sum fun i hi => by rw [same i hi]; simp

/-- A schedule can predict the context perfectly. This counterexample
uses the observer's clock, never a proposed biological mechanism. -/
theorem phase_only :
    ∃ (correct : Bool → ℕ → Bool) (choose : ℕ → Bool),
      (∀ t, correct (choose t) t = true) ∧ ∀ t, correct (!choose t) t = false :=
  ⟨fun a t => decide (a = decide (t/20%2 = 0)),fun t => decide (t/20%2 = 0),
    by simp,by simp⟩

theorem tick_gate (j r : ℕ) :
    (5/100:ℚ) ≤ (j:ℚ)/240 - r/240 ↔ r+12 ≤ j := by
  have h : (5/100:ℚ) ≤ (j:ℚ)/240 - r/240 ↔ (r:ℚ)+12 ≤ j := by
    constructor <;> intro e <;> linarith
  rw [h]
  norm_cast

theorem carried_or_relearned :
    ∃ held relearned : Fin 3 → Bool,
      held 0 = relearned 0 ∧ held 2 = relearned 2 ∧ held 1 ≠ relearned 1 :=
  ⟨fun _ => true,fun i => decide (i ≠ 1),by decide⟩

/-- Equal mean exploration gains can coexist with different numbers
of paired improvements. The gates in the desktop pilot are distinct. -/
theorem single_outlier :
    ∃ joint ref : Fin 4 → ℕ, (∑ i, joint i) = (∑ i, ref i) + 4 ∧
      (univ.filter (fun i => ref i < joint i)).card = 1 :=
  ⟨fun i => if i.val = 0 then 4 else 0, fun _ => 0, by decide⟩

theorem many_small_wins :
    ∃ joint ref : Fin 4 → ℕ, (∑ i, joint i) < (∑ i, ref i) ∧
      (univ.filter (fun i => ref i < joint i)).card = 3 :=
  ⟨fun i => if i.val = 0 then 0 else 1, fun i => if i.val = 0 then 4 else 0, by decide⟩

end Research.Conditioning.Evidence
