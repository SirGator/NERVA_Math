module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Grouped counterfactuals and retention

Each group has m distinct required decisions. A group succeeds only if
every one succeeds. For retention take exactly the groups that were
complete before the intervention, then count the surviving items of
those groups. No distribution or independence assumption is needed.
-/

namespace NERVA.Token.GroupRetention

variable {G : Type*} (groups : Finset G) (hits : G → ℕ) (m : ℕ)

/-- Count complete groups in a fixed risk set. -/
def complete : ℕ :=
  (groups.filter fun g => hits g = m).card

theorem indicator :
    complete groups hits m = ∑ g ∈ groups, if hits g = m then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [complete]

/-- Every complete group accounts for exactly m successes. -/
theorem complete_lower :
    m * complete groups hits m ≤ ∑ g ∈ groups, hits g := by
  rw [indicator, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  split <;> simp_all

/-- Each incomplete group contributes at most m - 1 successes. -/
theorem complete_upper (bounded : ∀ g ∈ groups, hits g ≤ m) :
    ∑ g ∈ groups, hits g ≤ groups.card * (m - 1) + complete groups hits m := by
  calc
    _ ≤ ∑ g ∈ groups, ((m - 1) + if hits g = m then 1 else 0) := by
      apply Finset.sum_le_sum
      intro g hg
      have := bounded g hg
      split <;> omega
    _ = _ := by
      rw [Finset.sum_add_distrib, indicator]
      simp

/-- A sharp interval for the number of successes on whole groups. -/
theorem bounds (positive : 0 < m) (bounded : ∀ g ∈ groups, hits g ≤ m) :
    (∑ g ∈ groups, hits g) - groups.card * (m - 1) ≤ complete groups hits m ∧
    complete groups hits m ≤ (∑ g ∈ groups, hits g) / m := by
  constructor
  · have := complete_upper groups hits m bounded
    omega
  · rw [Nat.le_div_iff_mul_le positive, Nat.mul_comm]
    exact complete_lower groups hits m

/-- Missing one answer per group destroys every complete group. -/
theorem one_missing (positive : 0 < m) :
    complete groups (fun _ => m - 1) m = 0 ∧
    (∑ _g ∈ groups, (m - 1)) = groups.card * (m - 1) := by
  have diff : m - 1 ≠ m := by omega
  simp [complete, diff]

/-- Both extremes are attained with 840 of 896 correct responses. -/
theorem novel_panel :
    let panel := Finset.range 56
    let dispersed : ℕ → ℕ := fun _ => 15
    let concentrated : ℕ → ℕ := fun i => if i < 52 then 16 else 2
    (∑ g ∈ panel, dispersed g) = 840 ∧
    (∑ g ∈ panel, concentrated g) = 840 ∧
    complete panel dispersed 16 = 0 ∧
    complete panel concentrated 16 = 52 := by
  decide

end NERVA.Token.GroupRetention
