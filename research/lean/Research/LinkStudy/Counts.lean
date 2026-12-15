module

public import Research.LinkStudy.Sampling

@[expose] public section

/-! The Pascal recursion grows expensive at k near n/2. Rewrite the same
integer counts using descending factorials, without floating-point tails. -/
namespace Research.LinkStudy.Counts
open Finset Sampling

def binom (n k : ℕ) := n.descFactorial k / k.factorial

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  rw [binom,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

def tail (n m k q : ℕ) :=
  ∑ j ∈ (range (k+1)).filter (q ≤ ·), binom m j * binom (n-m) (k-j)

theorem tail_eq (n m k q : ℕ) : tail n m k q = favorable n m k q := by
  simp only [tail, favorable, ways, binom_eq]

/-- Invalid sample sizes do not define a zero success rate. -/
def ratio (n m k q : ℕ) : Option (ℕ × ℕ) :=
  if m ≤ n ∧ k ≤ n then some (tail n m k q,binom n k) else none

theorem ratio_meaning {α : Type*} [DecidableEq α] {pool marked : Finset α}
    (inside : marked ⊆ pool) {k : ℕ} (possible : k ≤ pool.card) (q : ℕ) :
    ratio pool.card marked.card k q =
      some (((powersetCard k pool).filter (fun s => q ≤ (s ∩ marked).card)).card,
        (powersetCard k pool).card) := by
  rw [ratio,ite_eq_left ⟨card_le_card inside,possible⟩,threshold_count inside,
    card_powersetCard,binom_eq,tail_eq]

theorem valid_denominator {n m k q a b : ℕ} (ok : ratio n m k q = some (a,b)) : 0 < b := by
  unfold ratio at ok
  split_ifs at ok with h
  · have := (Prod.mk.inj (Option.some.inj ok)).2
    rw [← this,binom_eq]
    exact Nat.choose_pos h.2

end Research.LinkStudy.Counts
