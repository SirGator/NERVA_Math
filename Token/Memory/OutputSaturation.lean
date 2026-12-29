import NERVA.Dynamics.CellSaturation
import Token.Memory.DirectPorts

/-!
# Shared temperature with a second active output

A single competing neuron near the upper activity bound suffices.
All other neurons are still in the denominator of the actual observation.
-/
namespace NERVA.Token.DirectPorts
open NERVA.Dynamics.CellUpdate NERVA.Token.IntegratedOutput
noncomputable section

theorem competitor_bound {V : Type} [Fintype V] {T ε : ℝ} (pos : 0 < T)
    (o : Activity V) {i j : V} (other : j ≠ i) (hi : o i ≤ 1) (hj : 1-ε ≤ o j) :
    probability T o i ≤ 1 / (1 + Real.exp (-ε/T)) := by
  classical
  let score := fun k => o k / T
  have bound : Real.exp (-ε/T) ≤ Real.exp (score j + -score i) := by
    apply Real.exp_le_exp.mpr
    simp only [score, ← sub_eq_add_neg, ← sub_div]
    exact (div_le_div_iff_of_pos_right pos).mpr (by linarith)
  change maskedSoftmax Finset.univ score i ≤ _
  rw [← maskedSoftmax_shift _ _ (-score i), maskedSoftmax,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_neg_cancel, Real.exp_zero]
  apply one_div_le_one_div_of_le (by positivity)
  have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨other, Finset.mem_univ _⟩
  have single := Finset.single_le_sum
    (f := fun k => Real.exp (score k + -score i)) (fun k _ => (Real.exp_pos _).le) hj'
  exact add_le_add_right (bound.trans single) 1

/-- At the dialogue temperature, a competitor at 0.999 or above prevents
any other output from receiving more than 20/39 of the probability mass. -/
theorem competing_dialogue {V : Type} [Fintype V] (o : Activity V) {i j : V}
    (other : j ≠ i) (hi : o i ≤ 1) (hj : (999:ℝ)/1000 ≤ o j) :
    probability (1/50) o i ≤ 20/39 := by
  refine le_trans (competitor_bound (ε := 1/1000) (by norm_num) o other hi (by linarith)) ?_
  have h := Real.add_one_le_exp (-(1/1000)/(1/50))
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- A bound for the contribution of the most recent current to a dialogue
logit. The slope along paths through previous ticks requires separate terms. -/
theorem recent_logit (r c m b z : ℝ) {a x : ℝ} (hx : |x| ≤ 1) (ha : |a| ≤ 21/5)
    (high : 999/1000 ≤ step r a c m b z x) :
    |deriv (fun w => step r a c m b w x / (1/50)) z| ≤ 31/100 := by
  have h := current_sensitivity r a c m b z hx
  have g : 1-|step r a c m b z x| ≤ 1/1000 := by
    linarith [le_abs_self (step r a c m b z x)]
  have t := mul_le_mul_of_nonneg_left g
    (show 0 ≤ 2+|a| by positivity)
  rw [deriv_div_const, abs_div, abs_of_pos (show (0:ℝ)<1/50 by norm_num)]
  linarith

end
end NERVA.Token.DirectPorts
