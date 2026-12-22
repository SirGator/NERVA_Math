module

public import Mathlib

@[expose] public section

/-! LR-0088. Locally adapting receptors, in exact real arithmetic. -/
namespace Research.Perception.SensoryAdaptation

open Finset

def update (α b x : ℝ) : ℝ := b + α * (x - b)

def trace (α : ℝ) (x : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | t + 1 => update α (trace α x initial t) (x t)

def residual (α : ℝ) (x : ℕ → ℝ) (initial : ℝ) (t : ℕ) : ℝ :=
  x t - trace α x initial t

def phasic (x : ℕ → ℝ) (t : ℕ) : ℝ := x (t + 1) - x t

theorem update_interval {α b x lo hi : ℝ} (rate : α ∈ Set.Icc (0 : ℝ) 1)
    (state : b ∈ Set.Icc lo hi) (input : x ∈ Set.Icc lo hi) :
    update α b x ∈ Set.Icc lo hi := by
  obtain ⟨a0, a1⟩ := rate
  obtain ⟨bl, bh⟩ := state
  obtain ⟨xl, xh⟩ := input
  constructor
  · unfold update
    nlinarith [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr bl),
      mul_nonneg a0 (sub_nonneg.mpr xl)]
  · unfold update
    nlinarith [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr bh),
      mul_nonneg a0 (sub_nonneg.mpr xh)]

/-! Bounded amplification for a group of brightness receptors. -/

noncomputable def exposureReference (α reference level : ℝ) : ℝ :=
  max level (update α reference level)

theorem exposure_reference_interval {α reference level lo hi : ℝ}
    (blend : α ∈ Set.Icc (0 : ℝ) 1) (old : reference ∈ Set.Icc lo hi)
    (observed : level ∈ Set.Icc lo hi) :
    exposureReference α reference level ∈ Set.Icc lo hi := by
  have adapted := update_interval blend old observed
  exact ⟨le_trans observed.1 (le_max_left _ _), max_le observed.2 adapted.2⟩

noncomputable def exposureGain (limit floor reference level : ℝ) : ℝ :=
  min limit (max 1 (reference / max floor level))

theorem exposure_gain_interval {limit floor reference level : ℝ} (bounded : 1 ≤ limit) :
    exposureGain limit floor reference level ∈ Set.Icc (1 : ℝ) limit :=
  ⟨le_min bounded (le_max_left _ _), min_le_left _ _⟩

noncomputable def exposureRate (cap gain input : ℝ) : ℝ := min cap (gain * input)

theorem exposure_rate_interval {cap limit gain input : ℝ}
    (signal : input ∈ Set.Icc (0 : ℝ) cap) (amplification : gain ∈ Set.Icc (1 : ℝ) limit) :
    exposureRate cap gain input ∈ Set.Icc input (min cap (limit * input)) := by
  have lower := mul_le_mul_of_nonneg_right amplification.1 signal.1
  rw [one_mul] at lower
  exact ⟨le_min signal.2 lower,
    le_min (min_le_left _ _)
      ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right amplification.2 signal.1))⟩

theorem exposure_rate_lt_reference {cap limit gain input reference : ℝ}
    (signal : input ∈ Set.Icc (0 : ℝ) cap) (amplification : gain ∈ Set.Icc (1 : ℝ) limit)
    (too_dark : limit * input < reference) : exposureRate cap gain input < reference :=
  lt_of_le_of_lt ((exposure_rate_interval signal amplification).2.trans (min_le_right _ _))
    too_dark

theorem trace_interval {α lo hi b : ℝ} {x : ℕ → ℝ}
    (rate : α ∈ Set.Icc (0 : ℝ) 1) (state : b ∈ Set.Icc lo hi)
    (input : ∀ t, x t ∈ Set.Icc lo hi) (t : ℕ) : trace α x b t ∈ Set.Icc lo hi := by
  induction t with
  | zero => exact state
  | succ t ih => exact update_interval rate ih (input t)

theorem signed_residual_bounds {α b : ℝ} {x : ℕ → ℝ}
    (rate : α ∈ Set.Icc (0 : ℝ) 1) (state : b ∈ Set.Icc (0 : ℝ) 1)
    (input : ∀ t, x t ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    residual α x b t ∈ Set.Icc (-1 : ℝ) 1 := by
  have ⟨bl, bh⟩ := trace_interval rate state input t
  have ⟨xl, xh⟩ := input t
  change -1 ≤ x t - trace α x b t ∧ x t - trace α x b t ≤ 1
  constructor <;> linarith

theorem update_residual (α b x : ℝ) : x - update α b x = (1 - α) * (x - b) := by
  unfold update
  ring

theorem constant_residual (α b x : ℝ) (t : ℕ) :
    residual α (fun _ => x) b t = (1 - α)^t * (x - b) := by
  induction t with
  | zero => simp [residual, trace]
  | succ t ih =>
    rw [show residual α (fun _ => x) b (t + 1) =
      x - update α (trace α (fun _ => x) b t) x from rfl, update_residual, pow_succ]
    change (1 - α) * residual α (fun _ => x) b t = _
    rw [ih]
    ring

theorem initially_matched (α x : ℝ) (t : ℕ) : residual α (fun _ => x) x t = 0 := by
  rw [constant_residual, sub_self, mul_zero]

theorem constant_phasic (x : ℝ) (t : ℕ) : phasic (fun _ => x) t = 0 := by
  simp [phasic]

theorem phasic_shift (x : ℕ → ℝ) (c : ℝ) (t : ℕ) :
    phasic (fun s => x s + c) t = phasic x t := by
  unfold phasic
  ring

theorem update_add (α b c x y : ℝ) :
    update α (b + c) (x + y) = update α b x + update α c y := by
  unfold update
  ring

theorem trace_add (α b c : ℝ) (x y : ℕ → ℝ) (t : ℕ) :
    trace α (fun s => x s + y s) (b + c) t = trace α x b t + trace α y c t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [trace, ih, update_add]

theorem residual_add (α b c : ℝ) (x y : ℕ → ℝ) (t : ℕ) :
    residual α (fun s => x s + y s) (b + c) t = residual α x b t + residual α y c t := by
  unfold residual
  rw [trace_add]
  ring

theorem residual_fixed_shift (α b c : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    residual α (fun s => x s + c) (b + c) t = residual α x b t := by
  rw [residual_add, initially_matched, add_zero]

variable {I : Type*}

noncomputable def contrast (neighbours : I → Finset I) (x : I → ℝ) (i : I) : ℝ :=
  (∑ j ∈ neighbours i, (x i - x j)) / (neighbours i).card

theorem contrast_add_constant (n : I → Finset I) (x : I → ℝ) (c : ℝ) (i : I) :
    contrast n (fun j => x j + c) i = contrast n x i := by
  unfold contrast
  simp only [add_sub_add_right_eq_sub]

theorem contrast_constant (n : I → Finset I) (c : ℝ) (i : I) :
    contrast n (fun _ => c) i = 0 := by simp [contrast]

theorem empty_contrast (n : I → Finset I) (x : I → ℝ) (i : I) (h : n i = ∅) :
    contrast n x i = 0 := by simp [contrast, h]

noncomputable def readout (n : I → Finset I) (α weight : ℝ) (x : ℕ → I → ℝ)
    (initial : I → ℝ) (t : ℕ) (i : I) : ℝ :=
  contrast n (x t) i
    + weight * contrast n (fun j => residual α (fun s => x s j) (initial j) t) i

/-- A spatially constant but temporally arbitrary common offset cancels,
    provided each receptor uses the same rate and shares the initial offset. -/
theorem readout_common_history (n : I → Finset I) (α weight b : ℝ)
    (x : ℕ → I → ℝ) (initial : I → ℝ) (light : ℕ → ℝ) (t : ℕ) (i : I) :
    readout n α weight (fun s j => x s j + light s) (fun j => initial j + b) t i =
      readout n α weight x initial t i := by
  unfold readout
  simp only [contrast_add_constant, residual_add]

theorem readout_persistent_spatial (n : I → Finset I) (α weight : ℝ) (x : I → ℝ)
    (t : ℕ) (i : I) :
    readout n α weight (fun _ => x) x t i = contrast n x i := by
  simp [readout, initially_matched, contrast_constant]

theorem unequal_rates_one_step (α β x : ℝ) :
    (x - update α 0 x) - (x - update β 0 x) = (β - α) * x := by
  unfold update
  ring

noncomputable def mean2 (a b : ℝ) : ℝ := (a + b) / 2

theorem mean2_swap (a b : ℝ) : mean2 a b = mean2 b a := by
  unfold mean2
  rw [add_comm a b]

/-- An external common threshold fits precisely when the worst positive
    score exceeds the strongest negative score. -/
theorem common_threshold_iff (bestRival leastOwn : ℝ) :
    (∃ cut : ℝ, bestRival < cut ∧ cut ≤ leastOwn) ↔ bestRival < leastOwn := by
  constructor
  · rintro ⟨cut, hRival, hOwn⟩
    exact hRival.trans_le hOwn
  · intro separated
    exact ⟨leastOwn, separated, le_rfl⟩

end Research.Perception.SensoryAdaptation
