module

public import Research.ActionChoice.Current
public import Research.LinkStudy.Degree

@[expose] public section

/-! LR-0086. Finite accounting for optional motor contact traces.
Neuron counts, recurrent contacts and dendritic state are separate costs.
The observation and decision budgets are held explicit. -/
namespace Research.ActionChoice.Scale
open Finset LinkStudy.Degree

/-- One scalar register for each listed contact and one adaptation
register per motor cell, with no additional bookkeeping. -/
def registers {A I : Type*} (motors : Finset A) (contacts : A → Finset I) : ℕ :=
  motors.card + ∑ j ∈ motors, (contacts j).card

theorem regular_registers {A I : Type*} (motors : Finset A) (contacts : A → Finset I)
    (k : ℕ) (uniform : ∀ j ∈ motors, (contacts j).card = k) :
    registers motors contacts = motors.card * (k+1) := by
  unfold registers
  rw [sum_congr rfl uniform]
  simp [Nat.mul_add, add_comm]

theorem joint_budget {n : ℕ} {p : Parents n} {A I : Type*}
    (motors : Finset A) (contacts : A → Finset I) (k degree b : ℕ)
    (uniform : ∀ j ∈ motors, (contacts j).card = k)
    (recurrent : ∀ j, (p j).card = degree) :
    count p + registers motors contacts ≤ b ↔
      n * degree + motors.card * (k+1) ≤ b := by
  rw [regular_count degree recurrent,regular_registers motors contacts k uniform]

/-- At fixed recurrent budget, increasing the population above the
old population already saturating it forces at least one lower degree. -/
theorem fixed_cost {m n d : ℕ} (larger : m < n) (positive : 0 < d)
    (p : Parents n) (cap : count p ≤ m*d) : ∃ j, (p j).card < d := by
  by_contra! h
  have lower : n*d ≤ count p := by
    have := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => h j)
    simpa [count] using this
  exact (Nat.mul_lt_mul_of_pos_right larger positive).not_ge (lower.trans cap)

theorem limited_access {A I : Type*} [DecidableEq I] (motors : Finset A)
    (contacts : A → Finset I) (pool : Finset I) (k : ℕ)
    (upper : ∀ j ∈ motors, (contacts j).card ≤ k)
    (too_many : motors.card * k < pool.card) :
    ∃ i ∈ pool, ∀ j ∈ motors, i ∉ contacts j := by
  have bound : (motors.biUnion contacts).card ≤ motors.card*k := by
    apply (card_biUnion_le).trans
    simpa using sum_le_sum upper
  by_contra! h
  have sub : pool ⊆ motors.biUnion contacts := fun i hi => mem_biUnion.mpr (h i hi)
  exact too_many.not_ge ((card_le_card sub).trans bound)

theorem same_targets :
    ∃ contacts : Bool → Finset ℕ,
      (∀ j, (contacts j).card = 2) ∧ (univ.biUnion contacts).card < 2*2 :=
  ⟨fun _ => {0,1}, by decide⟩

theorem exposure_budget {A : Type*} (motors : Finset A) (uses : A → ℕ)
    {k ticks : ℕ} (covered : ∀ j ∈ motors, k ≤ uses j)
    (one : ∑ j ∈ motors, uses j ≤ ticks) : motors.card * k ≤ ticks := by
  apply le_trans _ one
  simpa using sum_le_sum covered

/-- With one selected returning copy per tick, increasing the internal
population cannot remove this external sampling limit. -/
theorem untried {A : Type*} (motors : Finset A) (uses : A → ℕ)
    {ticks : ℕ} (one : ∑ j ∈ motors, uses j ≤ ticks) (short : ticks < motors.card) :
    ∃ j ∈ motors, uses j = 0 := by
  by_contra! h
  have pos : ∀ j ∈ motors, 1 ≤ uses j := fun j hj => Nat.pos_of_ne_zero (h j hj)
  have := exposure_budget motors uses pos one
  omega

end Research.ActionChoice.Scale
