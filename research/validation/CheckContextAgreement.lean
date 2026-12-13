import Research.Model.ContextMemory

/-! A sufficient certificate for retaining a shared first proposal.
All weights are integral ticket counts *after* allocation. The score
is a potential in units of 2⁻²⁴. No answer key is assumed. -/
namespace Research.ContextAgreement

/-- Distinct position sets have at least one unmatched position. -/
theorem one_unmatched (a b : Finset ℕ) (different : a ≠ b) :
    2 * (a ∩ b).card + 1 ≤ a.card + b.card := by
  have ha := Finset.inter_subset_left (s₁ := a) (s₂ := b)
  have hb := Finset.inter_subset_right (s₁ := a) (s₂ := b)
  have ca := Finset.card_le_card ha
  have cb := Finset.card_le_card hb
  by_contra bad
  have sameA := Finset.eq_of_subset_of_card_le ha (by omega)
  have sameB := Finset.eq_of_subset_of_card_le hb (by omega)
  exact different (sameA.symm.trans sameB)

/-- The non-identical competitor can share at most n positions
with the favourite. The two lengths sum to at least twice the
overlap plus one. Scaling by w covers both supported rules. -/
theorem support_cap (n k s w : ℕ) (small : k ≤ n) (gap : 2*k + 1 ≤ s) :
    w * (2*k) / (4*s) ≤ w * (2*n) / (4*(2*n+1)) := by
  have ratio : (2*k)*(4*(2*n+1)) ≤ (2*n)*(4*s) := by
    nlinarith [Nat.mul_le_mul_left n gap]
  have scaled := Nat.mul_le_mul_left w ratio
  have approx := Nat.mul_le_mul_right (4*(2*n+1)) (Nat.div_mul_le_self (w*(2*k)) (4*s))
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*(2*n+1))).2
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 4*s)
  calc
    _ = (w*(2*k)/(4*s) * (4*s)) * (4*(2*n+1)) := by ring
    _ ≤ (w*(2*k)) * (4*(2*n+1)) := approx
    _ = w*((2*k)*(4*(2*n+1))) := by ring
    _ ≤ w*((2*n)*(4*s)) := scaled
    _ = _ := by ring

/-- m tickets are for the shared proposal. Its score is at least
m * 2048. A rival gets at most cap per shared ticket and 2048 per
other ticket. Strictness makes the tie-breaking order irrelevant. -/
theorem shared_wins (m cap favourite rival : ℕ)
    (low : m*2048 ≤ favourite)
    (high : rival ≤ m*cap + (8192-m)*2048)
    (margin : m*cap + (8192-m)*2048 < m*2048) :
    rival < favourite :=
  lt_of_le_of_lt high (lt_of_lt_of_le margin low)

/-- Sum the individual contributions. Every ticket is counted once,
either for the shared favourite or among the remaining proposals. -/
theorem ticket_certificate {ι : Type} (same other : Finset ι)
    (weight a b : ι → ℕ) (cap : ℕ)
    (total : (∑ i ∈ same, weight i) + (∑ i ∈ other, weight i) = 8192)
    (self : ∀ i ∈ same, a i = 2048)
    (near : ∀ i ∈ same, b i ≤ cap)
    (rest : ∀ i ∈ other, b i ≤ 2048)
    (margin : (∑ i ∈ same, weight i)*cap + (∑ i ∈ other, weight i)*2048 <
              (∑ i ∈ same, weight i)*2048) :
    (∑ i ∈ same, weight i*b i) + (∑ i ∈ other, weight i*b i) <
    (∑ i ∈ same, weight i*a i) + (∑ i ∈ other, weight i*a i) := by
  have remaining : 8192 - (∑ i ∈ same, weight i) = ∑ i ∈ other, weight i := by omega
  apply shared_wins (∑ i ∈ same, weight i) cap
  · rw [Finset.sum_mul]
    apply le_trans _ (Nat.le_add_right _ _)
    exact Finset.sum_le_sum fun i hi => by rw [self i hi]
  · rw [remaining, Finset.sum_mul, Finset.sum_mul]
    exact Nat.add_le_add (Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (near i hi))
      (Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (rest i hi))
  · rw [remaining]
    exact margin

/-- With half the score for agreeing on both endpoints, any other
answer receives at most 1024 per shared ticket. -/
theorem two_thirds (m cap : ℕ) (votes : 5462 ≤ m) (total : m ≤ 8192)
    (half : cap ≤ 1024) : m*cap + (8192-m)*2048 < m*2048 := by
  have h := Nat.mul_le_mul_left m half
  omega

/-- Both readers can give 1536 of 4096 tickets to position {0} and
1280 each to {1} and {1,2}. Even as the unique modal proposal in
both lists, {0} loses to {1} under both quantised overlap rules.
These are possible input masses, not a model of their frequency. -/
theorem common_mode_can_lose :
    1536 > (1280 : ℕ) ∧ 1536+1280+1280 = (4096 : ℕ) ∧
    2*1536*2048 < 2*1280*2048 + 2*1280*(2048*2/3 : ℕ) ∧
    2*1536*2048 < 2*1280*2048 + 2*1280*(1024*2/3 : ℕ) := by
  decide

end Research.ContextAgreement
