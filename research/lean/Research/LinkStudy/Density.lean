module

public import Research.LinkStudy.Sampling
public import Research.LinkStudy.Degree

@[expose] public section

/-! LR-0081. A fixed source set disjoint from the target is essential.
The marked-source mean is a finite design average, not a law for a
state-dependent active population. -/
namespace Research.LinkStudy.Density
open Finset

def expected (n m k : ℚ) := m*k/(n-1)

theorem direct_mean {α : Type*} [DecidableEq α] {pool marked : Finset α}
    (inside : marked ⊆ pool) (nonempty : 0 < pool.card)
    {k : ℕ} (possible : k ≤ pool.card) :
    (↑(∑ s ∈ powersetCard k pool, (s ∩ marked).card) : ℚ) / (pool.card.choose k) =
      expected (pool.card+1) marked.card k := by
  have pos : (0 : ℚ) < pool.card := by exact_mod_cast nonempty
  have total : (0 : ℚ) < pool.card.choose k := by exact_mod_cast Nat.choose_pos possible
  have count := congrArg (Nat.cast : ℕ → ℚ) (Sampling.first_moment inside k)
  unfold expected
  rw [add_sub_cancel_right, div_eq_div_iff total.ne' pos.ne', mul_comm, mul_comm (marked.card : ℚ),
    mul_comm _ (pool.card.choose k : ℚ)]
  simpa only [Nat.cast_mul] using count

theorem fixed_degree {n : ℚ} (hn : 1 < n) (k : ℚ) :
    expected n (n/16) k = k/16 + k/(16*(n-1)) := by
  unfold expected
  field_simp
  ring

theorem larger_pool {a b k : ℚ} (ha : 1 < a) (hb : a < b) (hk : 0 < k) :
    expected b (b/16) k < expected a (a/16) k := by
  rw [fixed_degree (ha.trans hb),fixed_degree ha]
  exact add_lt_add_right (div_lt_div_of_pos_left hk (by linarith) (by linarith)) _

theorem fixed_share {n : ℚ} (hn : 1 < n) (p : ℚ) :
    expected n (n/16) (p*(n-1)) = n*p/16 := by
  unfold expected
  field_simp

theorem fixed_budget {n : ℚ} (hn : 1 < n) (e : ℚ) :
    expected n (n/16) (e/n) = e/(16*(n-1)) := by
  unfold expected
  have pos : 0 < n := by linarith
  field_simp

/-- A subset of targets inherits this mean when its degree sum matches.
Just knowing the total budget of the whole graph is insufficient. -/
theorem subset_mean {n m k : ℚ} {α : Type*} (targets : Finset α)
    (degree : α → ℚ) (balanced : ∑ v ∈ targets, degree v = targets.card*k) :
    ∑ v ∈ targets, expected n m (degree v) = targets.card * expected n m k := by
  unfold expected
  rw [← sum_div,← mul_sum,balanced]
  ring

theorem target_bias :
    ∃ d : ℕ → ℚ, (∑ i ∈ range 4, d i) = 4*3/2 ∧
      (∀ i ∈ range 4, d i = 1 ∨ d i = 2) ∧ (∑ i ∈ range 2, d i) ≠ 2*3/2 := by
  refine ⟨fun i => if i < 2 then 1 else 2,?_,?_,?_⟩ <;> first | decide | norm_num [Finset.sum_range_succ]

theorem mean_not_threshold :
    ∃ a b : ℕ → ℕ, (∑ i ∈ range 2, a i) = (∑ i ∈ range 2, b i) ∧
      ((range 2).filter (fun i => 2 ≤ a i)).card = 1 ∧
      ((range 2).filter (fun i => 2 ≤ b i)).card = 0 :=
  ⟨fun i => if i = 0 then 2 else 0,fun _ => 1,by decide⟩

end Research.LinkStudy.Density
