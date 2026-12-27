module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Feedback between two neural populations

Distances between two trajectories in a core and a receiving region
obey a two-dimensional comparison system under the same future drive.
The receiver can send signals back. This file characterizes the strict
contraction test for that comparison system and the resulting memory
bound. The coefficients must bound the actual dynamics, including any
local state that contributes to the next tick. Average fan-in alone
does not establish the hypotheses.
-/

@[expose] public section

namespace NERVA.Dynamics.Feedback

noncomputable section

variable {a b c d ρ : ℝ}

/-- The core has radius 1 and the receiver radius ρ. -/
def Contracts (a b c d ρ : ℝ) : Prop :=
  0 < ρ ∧ a + b * ρ < 1 ∧ c + d * ρ < ρ

/-- Each self-gain must be below one, and their remaining margins
must exceed the product of the two cross-gains. This includes a
missing return path and a disconnected receiver. -/
theorem contracts_iff (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∃ ρ, Contracts a b c d ρ) ↔
      a < 1 ∧ d < 1 ∧ b * c < (1 - a) * (1 - d) := by
  constructor
  · rintro ⟨ρ, hρ, hx, hy⟩
    have ha : a < 1 := by linarith [mul_nonneg hb hρ.le]
    have hd : d < 1 := (mul_lt_mul_iff_left₀ hρ).mp (by linarith)
    refine ⟨ha, hd, ?_⟩
    calc
      b * c ≤ b * (ρ * (1 - d)) :=
        mul_le_mul_of_nonneg_left (by linarith) hb
      _ = b * ρ * (1 - d) := by ring
      _ < (1 - a) * (1 - d) :=
        mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hd)
  · rintro ⟨ha, hd, hloop⟩
    have hden := sub_pos.mpr hd
    have hlo := div_nonneg hc hden.le
    obtain hb | hb := hb.eq_or_lt
    · subst b
      refine ⟨c / (1 - d) + 1, by linarith, by simpa, ?_⟩
      have h : c / (1 - d) < c / (1 - d) + 1 := by linarith
      linarith [(div_lt_iff₀ hden).mp h]
    · have h : c / (1 - d) < (1 - a) / b := by
        rw [div_lt_div_iff₀ hden hb]
        simpa [mul_comm] using hloop
      obtain ⟨ρ, hl, hu⟩ := exists_between h
      exact ⟨ρ, lt_of_le_of_lt hlo hl, by linarith [(lt_div_iff₀ hb).mp hu],
        by linarith [(div_lt_iff₀ hden).mp hl]⟩

/-- Upper bound on the next radius in units of the initial radius. -/
def rate (a b c d ρ : ℝ) := max (a + b * ρ) (c / ρ + d)

theorem rate_lt_one (h : Contracts a b c d ρ) : rate a b c d ρ < 1 := by
  obtain ⟨hρ, hx, hy⟩ := h
  refine max_lt hx ?_
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hρ]
  linarith

/-- Rescaling forward and return gains in opposite directions changes
the relative radius that witnesses contraction. -/
theorem scale_loop {k : ℝ} (hk : 0 < k) :
    Contracts a (b / k) (k * c) d (k * ρ) ↔ Contracts a b c d ρ := by
  unfold Contracts
  have hb : b / k * (k * ρ) = b * ρ := by field_simp
  have hc : k * c + d * (k * ρ) = k * (c + d * ρ) := by ring
  rw [hb, hc, mul_pos_iff_of_pos_left hk, mul_lt_mul_iff_right₀ hk]

theorem scale_rate {k : ℝ} (hk : 0 < k) :
    rate a (b / k) (k * c) d (k * ρ) = rate a b c d ρ := by
  unfold rate
  rw [mul_div_mul_left _ _ hk.ne', show b / k * (k * ρ) = b * ρ by field_simp]

/-- Distances under a common future input. Each distance can include
synaptic variables as well as activities. -/
structure Comparison (a b c d : ℝ) (x y : ℕ → ℝ) : Prop where
  coreSelf : 0 ≤ a
  feedback : 0 ≤ b
  forward : 0 ≤ c
  receiverSelf : 0 ≤ d
  core : ∀ t, x (t + 1) ≤ a * x t + b * y t
  receiver : ∀ t, y (t + 1) ≤ c * x t + d * y t

variable {x y : ℕ → ℝ} {R : ℝ}

theorem Comparison.nonneg (s : Comparison a b c d x y) (hρ : 0 < ρ) :
    0 ≤ rate a b c d ρ :=
  le_trans (add_nonneg s.coreSelf (mul_nonneg s.feedback hρ.le)) (le_max_left _ _)

/-- Finite delay bound. At each step both radii shrink by the same
factor. The premises allow trajectories to start arbitrarily far apart. -/
theorem Comparison.envelope (s : Comparison a b c d x y) (hρ : 0 < ρ)
    (hR : 0 ≤ R) (hx : x 0 ≤ R) (hy : y 0 ≤ ρ * R) (t : ℕ) :
    x t ≤ R * rate a b c d ρ ^ t ∧ y t ≤ ρ * (R * rate a b c d ρ ^ t) := by
  let q := rate a b c d ρ
  have hq : 0 ≤ q := s.nonneg hρ
  have hcore : a + b * ρ ≤ q := le_max_left _ _
  have hout : c + d * ρ ≤ ρ * q := by
    have h : c / ρ + d ≤ q := le_max_right _ _
    linarith [(div_le_iff₀ hρ).mp (show c / ρ ≤ q - d by linarith)]
  induction t with
  | zero => simpa using And.intro hx hy
  | succ t ih =>
    let z := R * q ^ t
    have hz : 0 ≤ z := mul_nonneg hR (pow_nonneg hq _)
    change x (t + 1) ≤ R * q ^ (t + 1) ∧ y (t + 1) ≤ ρ * (R * q ^ (t + 1))
    rw [pow_succ]
    constructor
    · calc
        x (t + 1) ≤ a * x t + b * y t := s.core t
        _ ≤ a * z + b * (ρ * z) := add_le_add
          (mul_le_mul_of_nonneg_left ih.1 s.coreSelf)
          (mul_le_mul_of_nonneg_left ih.2 s.feedback)
        _ = (a + b * ρ) * z := by ring
        _ ≤ q * z := mul_le_mul_of_nonneg_right hcore hz
        _ = R * (q ^ t * q) := by unfold z; ring
    · calc
        y (t + 1) ≤ c * x t + d * y t := s.receiver t
        _ ≤ c * z + d * (ρ * z) := add_le_add
          (mul_le_mul_of_nonneg_left ih.1 s.forward)
          (mul_le_mul_of_nonneg_left ih.2 s.receiverSelf)
        _ = (c + d * ρ) * z := by ring
        _ ≤ ρ * q * z := mul_le_mul_of_nonneg_right hout hz
        _ = ρ * (R * (q ^ t * q)) := by unfold z; ring

/-- Under strict contraction any positive separation eventually fails. -/
theorem Comparison.eventually_small (s : Comparison a b c d x y)
    (h : Contracts a b c d ρ) (hR : 0 ≤ R) (hx : x 0 ≤ R) (hy : y 0 ≤ ρ * R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, x t < ε ∧ y t < ε := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (s.nonneg h.1) (rate_lt_one h)
  have h1 := hp.const_mul R
  rw [mul_zero] at h1
  have h2 := h1.const_mul ρ
  rw [mul_zero] at h2
  filter_upwards [h1.eventually (gt_mem_nhds hε), h2.eventually (gt_mem_nhds hε)] with t h₁ h₂
  have ht := s.envelope h.1 hR hx hy t
  exact ⟨lt_of_le_of_lt ht.1 h₁, lt_of_le_of_lt ht.2 h₂⟩

end

end NERVA.Dynamics.Feedback
