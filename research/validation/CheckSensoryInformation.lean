import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A balanced binary stimulus and a single binary observation at a fixed state.
The probabilities may be empirical frequencies. No independence of trials,
distributional extrapolation or behavioural interpretation is assumed. -/

namespace Research.SensoryInformation

open Real Set
noncomputable section

/-- Shannon mutual information in bits. The two rows of the conditional
table have success probabilities p and q. Each row has mass one half. -/
def bits (p q : ℝ) :=
  (binEntropy ((p + q) / 2) - (binEntropy p + binEntropy q) / 2) / log 2

private theorem curvature :
    ConcaveOn ℝ (Icc 0 1) (fun x => binEntropy x + 2 * x ^ 2) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (f' := fun x => log (1 - x) - log x + 4 * x)
    (f'' := fun x => -1 / (1 - x) - x⁻¹ + 4) (by fun_prop) ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    have h := (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).add
      (((hasDerivAt_id' x).pow 2).const_mul (2 : ℝ))
    convert h.hasDerivWithinAt using 1
    ring
  · intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    have left := ((hasDerivAt_id' x).const_sub (1 : ℝ)).log (sub_pos.mpr hx.2).ne'
    have h := (left.sub (hasDerivAt_log hx.1.ne')).add ((hasDerivAt_id' x).const_mul 4)
    convert h.hasDerivWithinAt using 1
    ring
  · intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    have hx₀ := hx.1
    have hx₁ := sub_pos.mpr hx.2
    field_simp
    nlinarith [sq_nonneg (2 * x - 1)]

theorem lower {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    (p - q) ^ 2 / (2 * log 2) ≤ bits p q := by
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := curvature.2 hp hq half half (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * p + 1 / 2 * q = (p + q) / 2 by ring] at h
  unfold bits
  rw [← div_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem upper {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    bits p q ≤ 1 := by
  unfold bits
  apply (div_le_iff₀ (by positivity : 0 < log 2)).mpr
  linarith [binEntropy_nonneg hp.1 hp.2, binEntropy_nonneg hq.1 hq.2,
    binEntropy_le_log_two (p := (p + q) / 2)]

theorem zero_iff {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    bits p q = 0 ↔ p = q := by
  constructor
  · intro h
    by_contra ne
    have pos : 0 < (p - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    exact (lt_irrefl (0 : ℝ)) ((lt_of_lt_of_le (by positivity) (lower hp hq)).trans_eq h)
  · rintro rfl
    simp [bits, show (p + p) / 2 = p by ring]

/-- Entries of the two conditional rows, including the low-rate outcome. -/
def entry (p q : ℝ) (stimulus high : Bool) :=
  let r := if stimulus then p else q
  if high then r else 1 - r

/-- All four joint frequencies equal the product of the marginals. -/
theorem independent_iff {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    (∀ s y, entry p q s y / 2 =
      (1 / 2) * ((entry p q true y + entry p q false y) / 2)) ↔ bits p q = 0 := by
  rw [zero_iff hp hq]
  constructor
  · intro h
    have e := h true true
    simp [entry] at e
    linarith
  · rintro rfl s y
    cases y <;> simp [entry] <;> ring

/-- Among m pairs, a and b count the two orientations of a discordant
pair and c counts high/high. Equal counts in opposite directions cancel. -/
theorem paired {m a b c : ℕ} (hm : 0 < m) (valid : a + b + c ≤ m) :
    let p : ℝ := ((a : ℝ) + c) / m
    let q : ℝ := ((b : ℝ) + c) / m
    (((a : ℝ) - b) / m) ^ 2 / (2 * log 2) ≤ bits p q ∧ (bits p q = 0 ↔ a = b) := by
  have pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp : ((a : ℝ) + c) / m ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one pos).mpr (by exact_mod_cast (show a + c ≤ m by omega))⟩
  have hq : ((b : ℝ) + c) / m ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one pos).mpr (by exact_mod_cast (show b + c ≤ m by omega))⟩
  dsimp only
  constructor
  · have h := lower hp hq
    rwa [← sub_div, add_sub_add_right_eq_sub] at h
  · rw [zero_iff hp hq, div_left_inj₀ pos.ne', add_left_inj, Nat.cast_inj]

private theorem flips {ι : Type*} (trials : List ι) (f g : ι → Bool) :
    trials.countP f ≤ trials.countP g + trials.countP (fun i => f i != g i) ∧
    trials.countP g ≤ trials.countP f + trials.countP (fun i => f i != g i) := by
  induction trials with
  | nil => simp
  | cons i trials ih =>
    cases a : f i <;> cases b : g i <;> simp [a, b] <;> omega

/-- If the rates become equal after a matched intervention, at least
the original count gap many binary responses must have changed. -/
theorem intervention {ι : Type*} (trials : List ι) (a b afterA afterB : ι → Bool)
    (collapse : trials.countP afterA = trials.countP afterB) :
    Nat.dist (trials.countP a) (trials.countP b) ≤
      trials.countP (fun i => a i != afterA i) + trials.countP (fun i => b i != afterB i) := by
  have ha := flips trials a afterA
  have hb := flips trials b afterB
  unfold Nat.dist
  omega

/-- At one state the high bit perfectly reports the stimulus. At another
state its meaning reverses. Pooling the two equally hides both effects. -/
theorem opposite_states :
    bits 1 0 = 1 ∧ bits 0 1 = 1 ∧ bits ((1 + 0) / 2) ((0 + 1) / 2) = 0 := by
  have h : log 2 ≠ 0 := (show 0 < log 2 by positivity).ne'
  simp [bits, div_self h, show ((2 : ℝ)⁻¹ + 2⁻¹) / 2 = 2⁻¹ by ring]

end
end Research.SensoryInformation
