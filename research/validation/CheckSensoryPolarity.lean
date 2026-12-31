import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Contacts within a fixed core, classified by the polarity of their source.
The restriction is on removals only. Neither sign is required to grow. -/
namespace Research.SensoryPolarity

open Finset

inductive Sign where
  | exc | inh
  deriving DecidableEq

def supported (s : Sign) : Prop := s = .exc

/-- At each deadline only supported contacts can be removed. The two
balances exclude sign changes, rewiring across the core boundary and
alternative removal paths. Counts refer to contacts, not their weights. -/
structure Trace where
  count : ℕ → Sign → ℕ
  born : ℕ → Sign → ℕ
  removed : ℕ → List Sign
  eligible : ∀ t s, s ∈ removed t → supported s
  balance : ∀ t s, count (t + 1) s + (removed t).count s = count t s + born t s

variable (x : Trace)

theorem protected_contacts (t : ℕ) : (x.removed t).count .inh = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro h
  have contra : Sign.inh = .exc := x.eligible t .inh h
  contradiction

theorem inhibitory_monotone : Monotone (fun t => x.count t .inh) := by
  apply monotone_nat_of_le_succ
  intro t
  have h := x.balance t .inh
  rw [protected_contacts] at h
  omega

/-- Exact accounting on any finite prefix, including contacts formed
and removed within the prefix. -/
theorem totals (n : ℕ) :
    x.count n .inh = x.count 0 .inh + ∑ t ∈ range n, x.born t .inh ∧
    x.count n .exc + (∑ t ∈ range n, (x.removed t).count .exc) =
      x.count 0 .exc + ∑ t ∈ range n, x.born t .exc := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    have hi := x.balance n .inh
    rw [protected_contacts] at hi
    have he := x.balance n .exc
    omega

def share (i e : ℕ) := (i : ℚ) / ((i + e : ℕ) : ℚ)

/-- Division-free criterion on gross births and retirements. Both
populations together must be nonempty at the two observation times. -/
theorem share_rises {i e i' e' bi be de : ℕ} (before : 0 < i + e)
    (after : 0 < i' + e') (hi : i' = i + bi) (he : e' + de = e + be) :
    share i e < share i' e' ↔ i * be < e * bi + i * de := by
  unfold share
  rw [div_lt_div_iff₀ (by exact_mod_cast before) (by exact_mod_cast after)]
  have scale : i * e' + i * de = i * e + i * be := by
    rw [← Nat.mul_add, he, Nat.mul_add]
  norm_cast
  subst i'
  constructor <;> intro <;> nlinarith

theorem trajectory (n : ℕ)
    (before : 0 < x.count 0 .inh + x.count 0 .exc)
    (after : 0 < x.count n .inh + x.count n .exc) :
    share (x.count 0 .inh) (x.count 0 .exc) < share (x.count n .inh) (x.count n .exc) ↔
      x.count 0 .inh * (∑ t ∈ range n, x.born t .exc) <
      x.count 0 .exc * (∑ t ∈ range n, x.born t .inh) +
      x.count 0 .inh * (∑ t ∈ range n, (x.removed t).count .exc) :=
  share_rises before after (totals x n).1 (totals x n).2

theorem observed {bi be de : ℕ} (hi : 650 = 390 + bi) (he : 133 + de = 1654 + be) :
    bi = 260 ∧ de = be + 1521 ∧ share 390 1654 < share 650 133 := by
  exact ⟨by omega, by omega, by norm_num [share]⟩

/-- More inhibitory contacts need not mean a higher proportion. -/
theorem dilution : 1 < (2 : ℕ) ∧ share 2 4 < share 1 1 := by
  norm_num [share]

/-- More contacts can carry less total inhibitory amplitude in a window. -/
theorem smaller_input :
    ∃ a b : List ℚ, a.length < b.length ∧ b.sum < a.sum ∧ ∀ x ∈ a ++ b, 0 < x := by
  refine ⟨[1], [1/4, 1/4], ?_⟩
  norm_num

end Research.SensoryPolarity
