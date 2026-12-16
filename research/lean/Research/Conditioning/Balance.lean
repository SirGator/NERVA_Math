module

public import Research.Conditioning.Regions
public import Research.Scaling.Feedback

@[expose] public section

/-! LR-0087. Optional reduced comparison for an integrated scalar
response. Excitatory and inhibitory arrivals share a measurement
window. Neither topology nor mean activity fixes their relative phase. -/
namespace Research.Conditioning.Balance

noncomputable section

def net (e i : ℝ) := e-i

theorem recruitment_iff (e i threshold : ℝ) :
    threshold ≤ net e i ↔ threshold + i ≤ e := by
  unfold net
  constructor <;> intro h <;> linarith

theorem common_drive (e i z : ℝ) : net (e+z) (i+z) = net e i := by
  unfold net
  ring

theorem dilution {e i threshold : ℝ} (quiet : net e i < threshold)
    {k : ℝ} (density : 1 ≤ k) (dominates : e ≤ i) :
    net (k*e) (k*i) < threshold := by
  unfold net at *
  nlinarith [mul_nonneg (sub_nonneg.mpr density) (sub_nonneg.mpr dominates)]

theorem unbalanced_scaling {e i threshold : ℝ} (excess : i < e) (k : ℝ) :
    threshold ≤ net (k*e) (k*i) ↔ threshold / (e-i) ≤ k := by
  rw [div_le_iff₀ (sub_pos.mpr excess)]
  unfold net
  ring_nf

theorem phase_counterexample :
    net 1 1 < 1 ∧ net 1 0 ≥ 1 ∧ net 1 1 = net 1 0 + net 0 1 := by norm_num [net]

/-- Comparison with an affine recurrence. The specified ceiling yields a
uniform upper bound here. No analogous gain is assumed for the graph. -/
theorem activity_box (r : ℕ → ℝ) {q u cap : ℝ} (gain : 0 ≤ q)
    (room : q*cap+u ≤ cap) (start : r 0 ≤ cap)
    (step : ∀ i, r (i+1) ≤ q*r i+u) (n : ℕ) : r n ≤ cap := by
  induction n with
  | zero => exact start
  | succ n ih =>
    exact (step n).trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih gain) _).trans room)

theorem clamped_oscillator :
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ n, r (n+1) = 1-r n) ∧ (∀ n, r (n+1) ≠ r n) := by
  refine ⟨fun n => if n%2 = 0 then 0 else 1,?_,?_,?_⟩
  · intro n
    dsimp
    split <;> norm_num
  · intro n
    dsimp
    split_ifs <;> first | omega | norm_num
  · intro n
    dsimp
    split_ifs <;> first | omega | norm_num

end
end Research.Conditioning.Balance
