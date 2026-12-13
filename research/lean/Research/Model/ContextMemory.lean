import Research.Model.FastMemory

/-! Voting on sets of text positions. The stability bound compares
rational expected overlap and quantised overlap on a *fixed* proposal
set. It assumes conservation of mass and per-vote error bounds. -/
namespace Research.ContextMemory

def dice (a b : Finset ℕ) : ℚ :=
  (2 * ((a ∩ b).card : ℚ)) / ((a.card : ℚ) + b.card)

theorem dice_range (a b : Finset ℕ) : 0 ≤ dice a b ∧ dice a b ≤ 1 := by
  have ha : ((a ∩ b).card : ℚ) ≤ a.card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_left (s₁ := a) (s₂ := b))
  have hb : ((a ∩ b).card : ℚ) ≤ b.card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := a) (s₂ := b))
  have hn : (0 : ℚ) ≤ (a ∩ b).card := Nat.cast_nonneg _
  unfold dice
  by_cases h : (a.card : ℚ) + b.card = 0
  · simp [h]
  · have pos : (0 : ℚ) < a.card + (b.card : ℚ) :=
      lt_of_le_of_ne (by linarith) (Ne.symm h)
    exact ⟨div_nonneg (by linarith) pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩

theorem self_overlap (a : Finset ℕ) (h : a.Nonempty) : dice a a = 1 := by
  have pos : (0 : ℚ) < a.card := by exact_mod_cast h.card_pos
  simp only [dice, Finset.inter_self]
  apply (div_eq_iff (by linarith : (a.card : ℚ) + a.card ≠ 0)).mpr
  ring

variable {ι : Type}

def value (s : Finset ι) (p d : ι → ℚ) : ℚ := ∑ i ∈ s, p i * d i

theorem count_once (s : Finset ι) (p : ι → ℚ) (one : ∑ i ∈ s, p i = 1) :
    value s p (fun _ => 1) = 1 := by
  simpa [value] using one

theorem centred (p q d e : ℚ) (hd : 0 ≤ d ∧ d ≤ 1) (bound : p - q ≤ e ∧ q - p ≤ e) :
    2*(p*d - q*d) ≤ e + (p-q) := by
  rcases le_total p q with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) hd.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hd.2)]

/-- Conserving total mass halves the bound obtained by adding
absolute per-vote deviations, even when the votes are dependent. -/
theorem mass_error (s : Finset ι) (p q d : ι → ℚ) (e : ℚ)
    (same : ∑ i ∈ s, p i = ∑ i ∈ s, q i)
    (rangeD : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ 1)
    (bound : ∀ i ∈ s, p i - q i ≤ e ∧ q i - p i ≤ e) :
    2 * (value s p d - value s q d) ≤ s.card * e := by
  have h := Finset.sum_le_sum (s := s)
    (fun i hi => centred (p i) (q i) (d i) e (rangeD i hi) (bound i hi))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, same, sub_self, add_zero, Finset.sum_const, nsmul_eq_mul] at h
  exact h

theorem similarity_error (s : Finset ι) (q d approxD : ι → ℚ) (step : ℚ)
    (one : ∑ i ∈ s, q i = 1) (pos : ∀ i ∈ s, 0 ≤ q i)
    (floorD : ∀ i ∈ s, approxD i ≤ d i ∧ d i ≤ approxD i + step) :
    value s q approxD ≤ value s q d ∧ value s q d ≤ value s q approxD + step := by
  constructor
  · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (floorD i hi).1 (pos i hi)
  · have h := Finset.sum_le_sum (s := s)
      (fun i hi => mul_le_mul_of_nonneg_left (floorD i hi).2 (pos i hi))
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,one,one_mul] at h
    exact h

/-- An apparent loss of value after rounding is bounded by the mass
uncertainty for both answers and just one downward quantisation step. -/
theorem regret (s : Finset ι) (p q a b qa qb : ι → ℚ) (e step : ℚ)
    (oneP : ∑ i ∈ s, p i = 1) (oneQ : ∑ i ∈ s, q i = 1)
    (pos : ∀ i ∈ s, 0 ≤ q i)
    (bound : ∀ i ∈ s, p i - q i ≤ e ∧ q i - p i ≤ e)
    (ra : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (rb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    (fa : ∀ i ∈ s, qa i ≤ a i ∧ a i ≤ qa i + step)
    (fb : ∀ i ∈ s, qb i ≤ b i ∧ b i ≤ qb i + step)
    (win : value s q qa ≤ value s q qb) :
    value s p a - value s p b ≤ s.card * e + step := by
  have h := oneP.trans oneQ.symm
  have x := mass_error s p q a e h ra bound
  have y := mass_error s q p b e h.symm rb fun i hi => (bound i hi).symm
  have u := (similarity_error s q a qa step oneQ pos fa).2
  have v := (similarity_error s q b qb step oneQ pos fb).1
  linarith

theorem circuit_budget (n : ℕ) (h : n ≤ 64) :
    (n:ℚ)*(1/8192)+1/2048 ≤ 17/2048 := by
  have hx : (n : ℚ) ≤ 64 := by exact_mod_cast h
  linarith

/-- The gap to every rival exceeding the perturbation implies that the
rounded winner and the exact winner coincide. -/
theorem no_reversal (a b qa qb : ℚ) (bound : qa ≤ qb → a-b ≤ 17/2048)
    (gap : 17/2048 < a-b) : qb < qa := by
  exact lt_of_not_ge fun h => (not_le_of_gt gap) (bound h)

theorem recombination :
    let a : Finset ℕ := {0,1,2}
    let b : Finset ℕ := {2,3,4}
    let c : Finset ℕ := {0,1,2,3,4}
    (dice a a + dice a b)/2 = 2/3 ∧ (dice b a + dice b b)/2 = 2/3 ∧
    (dice c a + dice c b)/2 = 3/4 := by
  decide +kernel

theorem weighted_counterexample :
    let a : Finset ℕ := {0,1,2}
    let b : Finset ℕ := {2,3,4}
    let c : Finset ℕ := {0,1,2,3,4}
    (3*dice c a + dice c b)/4 < (3*dice a a + dice a b)/4 := by
  decide +kernel

/-- Every later shared affine transformation with positive leak
keeps k strict competitors ahead of the same excluded opening. -/
theorem keep_ahead (s : Finset ι) (v : ι → ℚ) (k : ℕ) (u : ℚ)
    (many : k ≤ s.card) (ahead : ∀ i ∈ s, u < v i)
    (r b : ℚ) (pos : 0 < r) :
    k ≤ (s.filter (fun i => r*u+b < r*v i+b)).card := by
  have eq : s.filter (fun i => r*u+b < r*v i+b) = s := by
    exact Finset.filter_true_of_mem fun i hi =>
      add_lt_add_left (mul_lt_mul_of_pos_left (ahead i hi) pos) _
  rwa [eq]

/-- Tail mass need be controlled separately from ticket quantisation.
The discarded hypotheses could favour the other answer by at most one. -/
theorem omitted_mass (a b x y t : ℚ) (lo : 0 ≤ t)
    (hx : 0 ≤ x) (hy : y ≤ 1) (gap : t < (1-t)*(a-b)) :
    (1-t)*b + t*y < (1-t)*a + t*x := by
  have l := mul_nonneg lo hx
  have r := mul_le_mul_of_nonneg_left hy lo
  linarith

theorem excluded_can_flip :
    ∃ (a b x y t : ℚ), 0 < t ∧ t < 1 ∧ a > b ∧
      0 ≤ x ∧ y ≤ 1 ∧ (1-t)*a + t*x < (1-t)*b + t*y := by
  exact ⟨3/5, 1/2, 0, 1, 1/10, by norm_num⟩

end Research.ContextMemory
