module

public import Research.Temporal.Integration

@[expose] public section

/-! LR-0081. Linear superposition relative to one evaluation time.
Impulse age is nonnegative, residual is the background at this time.
No reset, refractory effect, stochastic drive or change in threshold. -/
namespace Research.LinkStudy.Coincidence
open Finset

noncomputable def sumAt {m : ℕ} (a age : Fin m → ℝ) (τ r : ℝ) :=
  r + ∑ i, a i * Real.exp (-(age i)/τ)

variable {m : ℕ} {a age : Fin m → ℝ} {w h τ r θ : ℝ}

theorem limited (positive : 0 < τ) (cap : 0 ≤ w) (earlier : ∀ i, 0 ≤ age i)
    (weights : ∀ i, a i ≤ w) (reaches : θ ≤ sumAt a age τ r) :
    θ ≤ r + m*w := by
  have bound (i : Fin m) : a i * Real.exp (-(age i)/τ) ≤ w := by
    calc
      _ ≤ w * Real.exp (-(age i)/τ) :=
        mul_le_mul_of_nonneg_right (weights i) (Real.exp_pos _).le
      _ ≤ w := mul_le_of_le_one_right cap (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (earlier i)) positive.le))
  simpa using Temporal.Integration.coincidence_floor _ bound reaches

theorem floor_sum (positive : 0 < τ) (low : 0 ≤ w) (recent : ∀ i, age i ≤ h)
    (weights : ∀ i, w ≤ a i) :
    r + m*(w*Real.exp (-h/τ)) ≤ sumAt a age τ r := by
  have bound (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) :
      w * Real.exp (-h/τ) ≤ a i * Real.exp (-(age i)/τ) := by
    exact mul_le_mul (weights i)
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (recent i)) positive.le))
      (Real.exp_pos _).le (low.trans (weights i))
  unfold sumAt
  exact add_le_add_right (by simpa using sum_le_sum bound) _

/-- A sharp worst-case criterion over all admissible amplitudes and ages
at one fixed readout. No requirement of an arrival exactly at readout. -/
theorem robust_iff (positive : 0 < τ) (low : 0 ≤ w) (spread : 0 ≤ h) :
    (∀ a age : Fin m → ℝ, (∀ i, w ≤ a i) → (∀ i, age i ∈ Set.Icc 0 h) →
      θ ≤ sumAt a age τ r) ↔ θ ≤ r + m*(w*Real.exp (-h/τ)) := by
  constructor
  · intro always
    simpa [sumAt] using always (fun _ => w) (fun _ => h) (fun _ => le_rfl)
      (fun _ => ⟨spread,le_rfl⟩)
  · intro worst a age weights times
    exact worst.trans (floor_sum positive low (fun i => (times i).2) weights)

theorem initial_floor (positive : 0 < τ) (earlier : ∀ i, 0 ≤ age i)
    (weights : ∀ i, a i ≤ 0.065) (reaches : 1 ≤ sumAt a age τ 0) : 16 ≤ m := by
  have count := limited positive (by norm_num) earlier weights reaches
  by_contra! h
  have : (m:ℝ) ≤ 15 := by exact_mod_cast (show m ≤ 15 by omega)
  linarith

theorem learned_floor (positive : 0 < τ) (earlier : ∀ i, 0 ≤ age i)
    (weights : ∀ i, a i ≤ 0.82) (reaches : 1 ≤ sumAt a age τ 0) : 2 ≤ m := by
  have count := limited positive (by norm_num) earlier weights reaches
  by_contra! h
  have : (m:ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
  linarith

/-- A counterexample to using the sum of peak charges as a guarantee.
Each train has the same 16 impulse amplitudes. -/
theorem dispersed (positive : 0 < τ) :
    1 ≤ sumAt (fun _ : Fin 16 => 0.065) (fun _ => 0) τ 0 ∧
    sumAt (fun _ : Fin 16 => 0.065) (fun _ => τ) τ 0 < 1 := by
  have half : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  simp [sumAt,neg_div,div_self positive.ne']
  constructor <;> linarith

theorem residual_matters :
    1 ≤ sumAt (fun _ : Fin 1 => 0.82) (fun _ => 0) 4000 0.2 := by
  norm_num [sumAt]

end Research.LinkStudy.Coincidence
