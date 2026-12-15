module

public import Mathlib
public import Research.Temporal.Integration

@[expose] public section

/-! LR-0075. Support of the positive branch of a finite pair window.
No contribution from background subtraction, depression, modulation or other pairs. -/
namespace Research.Temporal.Plasticity

/-- Arrival at the contact is causal time zero for the pair.
Only a strictly early arrival belongs to the access probe. -/
def earlyPair (arrival image width : ℕ) := arrival < image ∧ image < arrival + width

theorem pair_band {arrival image width : ℕ} :
    earlyPair arrival image width ↔ arrival < image ∧ image-arrival < width := by
  unfold earlyPair
  omega

/-- There exists a strictly early final contact on a chain with identical
delay per hop in the pair window exactly when the latest possible hop fits. -/
theorem possible_depth {d image width : ℕ} (pos : 0 < d) :
    (∃ h : ℕ, 0 < h ∧ earlyPair (h*d) image width) ↔
      d < image ∧ image < ((image-1)/d)*d + width := by
  constructor
  · rintro ⟨h,hpos,early,fit⟩
    have le : h ≤ (image-1)/d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    have lower := Nat.mul_le_mul_right d (show 1 ≤ h from hpos)
    rw [one_mul] at lower
    have upper := Nat.mul_le_mul_right d le
    omega
  · rintro ⟨late,fit⟩
    have ge : 1 ≤ (image-1)/d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    have le := Nat.div_mul_le_self (image-1) d
    exact ⟨(image-1)/d,ge,by unfold earlyPair; omega⟩

noncomputable def addPair (w cap gain : ℝ) (arrival image width : ℕ) :=
  if arrival < image ∧ image < arrival + width then min cap (w+gain) else w

theorem new_crossing {w cap gain θ : ℝ} {a i width : ℕ} (miss : w < θ) :
    θ ≤ addPair w cap gain a i width ↔ earlyPair a i width ∧ θ ≤ cap ∧ θ-w ≤ gain := by
  unfold addPair earlyPair
  split_ifs with h
  · simp [h,le_min_iff,add_comm]
  · simp [h,not_le_of_gt miss]

theorem accumulation (weight : ℕ → ℝ) (step : ℝ)
    (limited : ∀ i, weight (i+1) ≤ weight i + step) (n : ℕ) :
    weight n ≤ weight 0 + n * step := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    linarith [limited n]

/-- If every subthreshold paired exposure gains at least g and the
weight never decreases, the first crossing is reached by the stated
budget. No approximation of a Rust floating-point update is assumed. -/
theorem reaches_by (w : ℕ → ℝ) (g θ : ℝ) (n : ℕ)
    (stable : Monotone w)
    (increase : ∀ i, i < n → w i < θ → w i + g ≤ w (i+1))
    (budget : θ ≤ w 0 + n*g) : θ ≤ w n := by
  by_contra! h
  have le : ∀ i ≤ n, w 0 + i*g ≤ w i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have l : i ≤ n := by omega
      have gain := increase i hi ((stable l).trans_lt h)
      push_cast
      linarith [ih l]
  exact h.not_ge (budget.trans (le n le_rfl))

open Research.Temporal.Integration

/-- Sufficient gain band for two possibly different weights. Each step
is one effective paired exposure. Neither probe has background drive.
The temporal alignment is externally wired. -/
theorem acquired_selectivity (x y : ℕ → ℝ)
    (first : x 0 ∈ Set.Icc (0.455:ℝ) 0.485)
    (second : y 0 ∈ Set.Icc (0.455:ℝ) 0.485)
    (stable : Monotone (fun i => x i + y i))
    (minGain : ∀ i, i < 16 → x i + y i < 1 → x i + y i + 0.009 ≤ x (i+1) + y (i+1))
    (left : ∀ i, x (i+1) ≤ x i + 0.0051)
    (right : ∀ i, y (i+1) ≤ y i + 0.0051) :
    potential (x 0) (y 0) 0 4000 < 1 ∧
    1 ≤ potential (x 16) (y 16) 0 4000 ∧ potential (x 16) (y 16) 4000 4000 < 1 := by
  obtain ⟨loX,hiX⟩ := first
  obtain ⟨loY,hiY⟩ := second
  constructor
  · simp [potential]
    linarith
  · have lower := reaches_by (fun i => x i + y i) 0.009 1 16 stable minGain (by norm_num; linarith)
    have l := accumulation x 0.0051 left 16
    have r := accumulation y 0.0051 right 16
    norm_num at l r
    exact internal_selectivity (by norm_num) lower (by linarith) (by linarith)

end Research.Temporal.Plasticity
