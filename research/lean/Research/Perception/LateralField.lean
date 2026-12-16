module

public import Mathlib

@[expose] public section

/-! LR-0090-A. A fixed presynaptic history, one sampled receiver, discrete
delays, and no reset between arrival and readout. Each pulse represents
one inhibitory contact event. Its charge is a nonnegative magnitude. -/
namespace Research.Perception.LateralField

noncomputable section

structure Pulse where
  distance : ℕ
  sent : ℕ
  charge : ℝ
  nonnegative : 0 ≤ charge

def visible (p : Pulse) (radius delay time : ℕ) : Prop :=
  p.distance ≤ radius ∧ p.sent + delay ≤ time

instance (p : Pulse) (r d t : ℕ) : Decidable (visible p r d t) := by
  unfold visible
  infer_instance

/-- At the readout tick, an incoming pulse already contributes. -/
def residual (p : Pulse) (q : ℝ) (r d t : ℕ) : ℝ :=
  if visible p r d t then p.charge * q^(t - (p.sent + d)) else 0

variable {p : Pulse} {q : ℝ} {r s d e t : ℕ}

theorem outside (far : r < p.distance) : residual p q r d t = 0 := by
  simp [residual,visible,not_le.mpr far]

theorem late (after : t < p.sent + d) : residual p q r d t = 0 := by
  simp [residual,visible,not_le.mpr after]

theorem arrives_now (inside : p.distance ≤ r) :
    residual p q r d (p.sent+d) = p.charge := by
  simp [residual,visible,inside]

theorem pulse_bounds (leak : q ∈ Set.Icc (0:ℝ) 1) :
    residual p q r d t ∈ Set.Icc (0:ℝ) p.charge := by
  unfold residual
  split
  · exact ⟨mul_nonneg p.nonnegative (pow_nonneg leak.1 _),
      mul_le_of_le_one_right p.nonnegative (pow_le_one₀ leak.1 leak.2)⟩
  · exact ⟨le_rfl,p.nonnegative⟩

theorem pulse_range (nonneg : 0 ≤ q) (expand : r ≤ s) :
    residual p q r d t ≤ residual p q s d t := by
  by_cases seen : visible p r d t
  · have large : visible p s d t := ⟨seen.1.trans expand,seen.2⟩
    simp [residual,seen,large]
  · rw [residual, ite_eq_right seen, residual]
    split
    · exact mul_nonneg p.nonnegative (pow_nonneg nonneg _)
    · exact le_rfl

/-- Extending a delay can increase the residual until the deadline.
After the deadline its contribution vanishes. -/
theorem later_stronger (leak : q ∈ Set.Ioo (0:ℝ) 1) (pos : 0 < p.charge)
    (inside : p.distance ≤ r) (order : d < e) (inTime : p.sent + e ≤ t) :
    residual p q r d t < residual p q r e t := by
  have early : visible p r d t := ⟨inside,by omega⟩
  have seen : visible p r e t := ⟨inside,inTime⟩
  rw [residual, ite_eq_left early, residual, ite_eq_left seen]
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_right_of_lt_one₀ leak.1 leak.2 (by omega)) pos

theorem time_peak (leak : q ∈ Set.Ioo (0:ℝ) 1) (pos : 0 < p.charge)
    (inside : p.distance ≤ r) (early : d < e) :
    residual p q r d (p.sent+e) < residual p q r e (p.sent+e) ∧
    residual p q r (e+1) (p.sent+e) = 0 :=
  ⟨later_stronger leak pos inside early le_rfl, late (by omega)⟩

theorem delay_plateau (one : q = 1) (inside : p.distance ≤ r)
    (inTime : p.sent + d ≤ t) : residual p q r d t = p.charge := by
  simp [residual,visible,one,inside,inTime]

variable {I : Type*} (pool : Finset I) (events : I → Pulse) (delay : I → ℕ)

def load (q : ℝ) (r t : ℕ) : ℝ :=
  ∑ i ∈ pool, residual (events i) q r (delay i) t

theorem load_bounds (leak : q ∈ Set.Icc (0:ℝ) 1) :
    load pool events delay q r t ∈ Set.Icc (0:ℝ) (∑ i ∈ pool, (events i).charge) :=
  ⟨Finset.sum_nonneg fun _ _ => (pulse_bounds leak).1,
   Finset.sum_le_sum fun _ _ => (pulse_bounds leak).2⟩

theorem field_range (nonneg : 0 ≤ q) (expand : r ≤ s) :
    load pool events delay q r t ≤ load pool events delay q s t :=
  Finset.sum_le_sum fun _ _ => pulse_range nonneg expand

theorem no_access (blocked : ∀ i ∈ pool, r < (events i).distance ∨
    t < (events i).sent + delay i) : load pool events delay q r t = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact (blocked i hi).elim outside late

/-- With a strictly positive leak factor, zero inhibition is equivalent
to absence of any positive pulse within both radius and deadline. -/
theorem access_iff (leak : q ∈ Set.Ioc (0:ℝ) 1) :
    0 < load pool events delay q r t ↔
      ∃ i ∈ pool, 0 < (events i).charge ∧ visible (events i) r (delay i) t := by
  have nn (i : I) (_ : i ∈ pool) : 0 ≤ residual (events i) q r (delay i) t :=
    (pulse_bounds ⟨leak.1.le,leak.2⟩).1
  unfold load
  rw [Finset.sum_pos_iff_of_nonneg nn]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  by_cases h : visible (events i) r (delay i) t
  · simp [residual,h,mul_pos_iff_of_pos_right (pow_pos leak.1 _)]
  · simp [residual,h]

/-- At a fixed contact budget, increasing reach by replacing the only
sender may *decrease* delivered inhibition. Both charges are one.
The old contact delivers now, the new one arrives one tick later. -/
theorem rewire_counterexample (q : ℝ) :
    residual ⟨2,0,1,by norm_num⟩ q 2 2 1 <
    residual ⟨1,0,1,by norm_num⟩ q 1 1 1 := by
  norm_num [residual,visible]

end
end Research.Perception.LateralField
