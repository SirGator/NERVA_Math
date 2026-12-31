import Research.Perception.SensoryAdaptation

/-!
Cyclic shifts of already centered data. Each shift starts from zero
eligibility. Only the target index wraps. Neither its temporal mean
nor the presynaptic signal is recomputed after shifting.
-/
namespace Research.CenteredShift
open Research.Perception.SensoryAdaptation
noncomputable section

abbrev Signal := ℕ → ℝ
variable {n : ℕ}

def avg (b : Fin n → ℝ) : ℝ := (∑ i, b i) / n

def evidence [NeZero n] (α : ℝ) (a : Signal) (b : Fin n → ℝ) (k : Fin n) : Signal :=
  trace α (fun t => a t * b (Fin.ofNat n t + k)) 0

theorem recurrence [NeZero n] (α : ℝ) (a : Signal) (b : Fin n → ℝ) (k : Fin n) (t : ℕ) :
    evidence α a b k (t + 1) = (1 - α) * evidence α a b k t +
      α * (a t * b (Fin.ofNat n t + k)) := by
  unfold evidence
  rw [trace, update]
  ring

theorem permutation [NeZero n] (b : Fin n → ℝ) (t : ℕ) :
    ∑ k, b (Fin.ofNat n t + k) = ∑ k, b k :=
  Equiv.sum_comp (Equiv.addLeft (Fin.ofNat n t)) b

/-- Sum over all offsets, including offset zero, at any fixed observation. -/
theorem sum_evidence [NeZero n] (α : ℝ) (a : Signal) (b : Fin n → ℝ) (t : ℕ) :
    ∑ k, evidence α a b k t = (∑ k, b k) * trace α a 0 t := by
  induction t with
  | zero => simp [evidence, trace]
  | succ t ih =>
    simp only [recurrence, Finset.sum_add_distrib, ← Finset.mul_sum, ih, permutation]
    rw [trace, update]
    ring

theorem mean_evidence [NeZero n] (α : ℝ) (a : Signal) (b : Fin n → ℝ) (t : ℕ) :
    avg (fun k => evidence α a b k t) = avg b * trace α a 0 t := by
  unfold avg
  rw [sum_evidence]
  ring

theorem constant_target [NeZero n] (α : ℝ) (a : Signal) (b : Fin n → ℝ) (t : ℕ) :
    avg (fun k => evidence α a b k t) = trace α (fun i => a i * avg b) 0 t := by
  rw [mean_evidence]
  induction t with
  | zero => simp [trace]
  | succ t ih =>
    simp only [trace, update]
    linear_combination (1 - α) * ih

/-- Only use this as a mean over controls when n > 1. -/
theorem excluding_zero [NeZero n] (α : ℝ) (a : Signal) (b : Fin n → ℝ) (t : ℕ) :
    (∑ k ∈ Finset.univ.erase (0 : Fin n), evidence α a b k t) =
      n * (avg b * trace α a 0 t) - evidence α a b 0 t := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_evidence, avg]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

/-- Summing or taking a fixed weighted readout in time preserves linearity.
The coefficients must be shared between shifts. -/
theorem weighted [NeZero n] (α : ℝ) (a : Signal) (b : Fin n → ℝ) (c : Signal) (T : ℕ) :
    avg (fun k => ∑ i ∈ Finset.range T, c i * evidence α a b k (i + 1)) =
      avg b * ∑ i ∈ Finset.range T, c i * trace α a 0 (i + 1) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, sum_evidence]
  ring

/-- The unobserved part of the exponential tail is an endpoint term.
Multiplication by α avoids a division at the degenerate rate α = 0. -/
theorem trace_total (α : ℝ) (a : Signal) (T : ℕ) :
    α * (∑ i ∈ Finset.range T, trace α a 0 (i + 1)) =
      α * (∑ i ∈ Finset.range T, a i) - (1 - α) * trace α a 0 T := by
  induction T with
  | zero => simp [trace]
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    simp only [trace, update]
    ring

/-- The prediction for a cumulative signed replay statistic. -/
theorem mean_total [NeZero n] (α : ℝ) (a : Signal) (b : Fin n → ℝ) (T : ℕ) :
    α * avg (fun k => ∑ i ∈ Finset.range T, evidence α a b k (i + 1)) =
      avg b * (α * (∑ i ∈ Finset.range T, a i) - (1 - α) * trace α a 0 T) := by
  have h := weighted α a b (fun _ => 1) T
  simp only [one_mul] at h
  rw [h, ← trace_total, mul_left_comm]

/-- A running residual need not have zero empirical mean. The finite
endpoint difference survives precisely because the old mean is used. -/
theorem residual_mean [NeZero n] (γ m : ℝ) (y : Signal) :
    n * γ * avg (fun i : Fin n => residual γ y m i.val) = trace γ y m n - m := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold avg
  rw [Fin.sum_univ_eq_sum_range (residual γ y m)]
  calc
    _ = ∑ i ∈ Finset.range n, γ * residual γ y m i := by
      rw [← Finset.mul_sum]
      field_simp
    _ = ∑ i ∈ Finset.range n, (trace γ y m (i + 1) - trace γ y m i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [trace, update, Perception.SensoryAdaptation.residual]
      ring
    _ = _ := by rw [Finset.sum_range_sub, trace]

theorem magnitude_bound [NeZero n] (α : ℝ) (a : Signal) (b : Fin n → ℝ) (t : ℕ) :
    |avg b * trace α a 0 t| ≤ avg (fun k => |evidence α a b k t|) := by
  rw [← mean_evidence]
  unfold avg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)

/-- One step of E, using signed evidence after the fixed contact polarity.
The scalar g combines the step size and gate. -/
def increment (W g w e : ℝ) : ℝ :=
  g * |e| * ((if 0 < e then W else 0) - w)

theorem split (W g w e : ℝ) :
    increment W g w e = g * (W / 2) * e + g * |e| * (W / 2 - w) := by
  rcases le_or_gt e 0 with h | h
  · rw [increment, ite_eq_right h.not_gt, abs_of_nonpos h]
    ring
  · rw [increment, ite_eq_left h, abs_of_pos h]
    ring

/-- At later steps the weights can already differ across replay copies.
Consequently the remaining term has the weight *inside* the shift average. -/
theorem mean_increment [NeZero n] (W g α : ℝ) (a : Signal) (b w : Fin n → ℝ) (t : ℕ) :
    avg (fun k => increment W g (w k) (evidence α a b k t)) =
      g * (W / 2) * (avg b * trace α a 0 t) +
      avg (fun k => g * |evidence α a b k t| * (W / 2 - w k)) := by
  rw [← mean_evidence]
  unfold avg
  simp only [split, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Both channels can be genuine residuals of the same normalized step
from zero. A finite two-sample mean survives centering. -/
theorem nonzero_example :
    let a := residual (1/2) (fun t => if t = 0 then 0 else 1) 0
    let b := fun i : Fin 2 => a i.val
    avg b = 1/2 ∧ avg (fun k => evidence (1/2) a b k 2) = 1/4 := by
  dsimp only
  rw [mean_evidence]
  norm_num [avg, Fin.sum_univ_two, Perception.SensoryAdaptation.residual, trace, update]

/-- With two cyclic shifts, a zero mean of signed evidence at every step
can coexist with positive mean weight change. The first step is silent. -/
theorem drift_example :
    let a := residual (1/2) (fun t => if t = 0 then 0 else 1) 0
    let y := fun t : ℕ => if t = 0 then (1:ℝ) else 1/4
    let b := fun i : Fin 2 => residual (1/2) y (1/2) i.val
    let e := evidence (1/2) a b
    avg b = 0 ∧ (∀ t, avg (fun k => e k t) = 0) ∧ (∀ k, e k 1 = 0) ∧
      e 0 2 = -(1/4) ∧ e 1 2 = 1/4 ∧
      avg (fun k => |e k 2|) = 1/4 ∧
      avg (fun k => increment 1 (1/2) (1/4) (e k 2)) = 1/32 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [avg, Fin.sum_univ_two, Perception.SensoryAdaptation.residual, trace, update]
  · intro t
    rw [mean_evidence]
    norm_num [avg, Fin.sum_univ_two, Perception.SensoryAdaptation.residual, trace, update]
  · intro k
    norm_num [evidence, Perception.SensoryAdaptation.residual, trace, update]
  · norm_num [avg, Fin.sum_univ_two, increment, evidence, Perception.SensoryAdaptation.residual,
      trace, update, Fin.ofNat]

end
end Research.CenteredShift
