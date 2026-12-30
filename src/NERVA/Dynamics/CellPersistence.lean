module

public import NERVA.Dynamics.CellUpdate

/-!
# Threshold persistence in the existing scalar NERVA cell

No new state or memory mechanism. Two one-sided tests give a lower
bound on how long a pulse can remain distinguishable from silence.
The tests hold at every step and allow different update fractions.
-/

@[expose] public section
namespace NERVA.Dynamics.CellUpdate.Persistence
open Real
noncomputable section

variable {m b z x p q : ℝ}

/-- Equilibria of a cell under constant drive are independent of
the three gate coefficients. The rate of approach need not be. -/
theorem fixed_iff (r a c : ℝ) :
    step r a c m b z x = x ↔ candidate m b z x = x := by
  have pos : 0 < fraction r a c z x := sigmoid_pos _
  have split : step r a c m b z x - x =
      fraction r a c z x * (candidate m b z x - x) := by
    unfold step
    ring
  rw [← sub_eq_zero, split, mul_eq_zero, or_iff_right pos.ne', sub_eq_zero]

/-- At the lower boundary the candidate only has to stay above the
threshold at the least drive. No monotonicity of the gated map required. -/
theorem lower (r a c : ℝ) (hm : 0 ≤ m) (hp : p ≤ x)
    {lo : ℝ} (hz : lo ≤ z) (stay : p ≤ candidate m b lo p) :
    p ≤ step r a c m b z x := by
  have hm' : candidate m b lo p ≤ candidate m b z x := by
    apply CellSelectivity.tanh_increasing.monotone
    exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hp hm) hz) b
  have hu : 0 ≤ fraction r a c z x := sigmoid_nonneg _
  have hv : 0 ≤ 1 - fraction r a c z x := sub_nonneg.mpr (sigmoid_le_one _)
  unfold step
  linarith [mul_le_mul_of_nonneg_left hp hv,
    mul_le_mul_of_nonneg_left (stay.trans hm') hu]

theorem upper (r a c : ℝ) (hm : 0 ≤ m) (hq : x ≤ q)
    {hi : ℝ} (hz : z ≤ hi) (stay : candidate m b hi q ≤ q) :
    step r a c m b z x ≤ q := by
  have hm' : candidate m b z x ≤ candidate m b hi q := by
    apply CellSelectivity.tanh_increasing.monotone
    exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hq hm) hz) b
  have hu : 0 ≤ fraction r a c z x := sigmoid_nonneg _
  have hv : 0 ≤ 1 - fraction r a c z x := sub_nonneg.mpr (sigmoid_le_one _)
  unfold step
  linarith [mul_le_mul_of_nonneg_left hq hv,
    mul_le_mul_of_nonneg_left (hm'.trans stay) hu]

/-- Persistence under silence is equivalent to one boundary test.
Necessity follows by starting exactly at the boundary. -/
theorem lower_iff (r a c : ℝ) (hm : 0 ≤ m) :
    (∀ y : ℝ, p ≤ y → p ≤ step r a c m b 0 y) ↔ p ≤ candidate m b 0 p := by
  constructor
  · intro h
    have hu : 0 < fraction r a c 0 p := sigmoid_pos _
    have hs := h p le_rfl
    unfold step at hs
    exact le_of_mul_le_mul_left (by linarith) hu
  · exact fun h _ hp => lower r a c hm hp le_rfl h

/-- Two trajectories started on opposite sides remain separated under
any shared or differing future drive satisfying their respective bounds. -/
theorem separation (r a c : ℝ) (hm : 0 ≤ m)
    (lo hi : ℝ) (up : p ≤ candidate m b lo p) (down : candidate m b hi q ≤ q)
    (u v X Y : ℕ → ℝ)
    (startX : p ≤ X 0) (startY : Y 0 ≤ q)
    (hX : ∀ i, X (i+1) = step r a c m b (u i) (X i))
    (hY : ∀ i, Y (i+1) = step r a c m b (v i) (Y i))
    (bu : ∀ i, lo ≤ u i) (bv : ∀ i, v i ≤ hi) (n : ℕ) :
    p-q ≤ X n - Y n := by
  have both : p ≤ X n ∧ Y n ≤ q := by
    induction n with
    | zero => exact ⟨startX,startY⟩
    | succ i ih =>
      rw [hX, hY]
      exact ⟨lower r a c hm ih.1 (bu i) up, upper r a c hm ih.2 (bv i) down⟩
  exact sub_le_sub both.1 both.2

end
end NERVA.Dynamics.CellUpdate.Persistence
