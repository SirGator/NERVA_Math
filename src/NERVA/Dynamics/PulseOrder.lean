module

public import NERVA.Dynamics.CellUpdate

/-!
# Resolving adjacent pulses in one input neuron

The cell starts at zero. It has no intrinsic bias, feedback current or
slow branch, and receives exactly one pulse in two ticks. The contrast
between two orders is the activity lost during one silent update.
The calculation concerns this coordinate only, before subsequent
recurrent propagation. It does not bound the full network's memory.
-/
@[expose] public section

namespace NERVA.Dynamics.PulseOrder

open Real CellUpdate
noncomputable section

/-- The state after a single pulse from rest does not depend on r or m. -/
def fresh (a c z : ℝ) := sigmoid (a*z+c) * tanh z

theorem pulse (r a c m z : ℝ) : step r a c m 0 z 0 = fresh a c z := by
  simp [step, candidate, fraction, fresh]

def gap (r a c m z : ℝ) :=
  step r a c m 0 z (step r a c m 0 0 0) -
    step r a c m 0 0 (step r a c m 0 z 0)

/-- Equal pulse count, equal elapsed time. Only the order changes. -/
theorem gap_eq (r a c m z : ℝ) :
    gap r a c m z =
      sigmoid (r*fresh a c z+c) * (fresh a c z - tanh (m*fresh a c z)) := by
  have quiet : step r a c m 0 0 0 = 0 := by simp [pulse, fresh]
  unfold gap
  rw [quiet, pulse]
  simp only [step, candidate, fraction, mul_zero, add_zero]
  ring

private theorem tanh_bound {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  have D (y : ℝ) : HasDerivAt (fun t => t - tanh t) (1-(1-tanh y ^ 2)) y :=
    (hasDerivAt_id' y).sub (tanh_gradient y)
  have mono : Monotone (fun t => t - tanh t) := by
    refine monotone_of_deriv_nonneg (fun y => (D y).differentiableAt) ?_
    intro y
    rw [(D y).deriv]
    linarith [sq_nonneg (tanh y)]
  simpa using mono hx

private theorem fresh_pos (a c : ℝ) {z : ℝ} (hz : 0 < z) : 0 < fresh a c z := by
  exact mul_pos (sigmoid_pos _) (by simpa using CellSelectivity.tanh_increasing hz)

/-- For a nonnegative memory below one the contrast is strictly positive.
Its magnitude is at most the fresh amplitude times the silent update fraction. -/
theorem quantitative (r a c : ℝ) {m z : ℝ} (hz : 0 < z) (lo : 0 ≤ m) (hi : m < 1) :
    let x := fresh a c z
    let u := sigmoid (r*x+c)
    0 < u*((1-m)*x) ∧ u*((1-m)*x) ≤ gap r a c m z ∧ gap r a c m z ≤ u*x := by
  have pos := fresh_pos a c hz
  have arg := mul_nonneg lo pos.le
  have ht : 0 ≤ tanh (m*fresh a c z) := by
    simpa using CellSelectivity.tanh_increasing.monotone arg
  dsimp only
  rw [gap_eq]
  exact ⟨mul_pos (sigmoid_pos _) (mul_pos (sub_pos.mpr hi) pos),
    mul_le_mul_of_nonneg_left (by linarith [tanh_bound arg]) (sigmoid_nonneg _),
    mul_le_mul_of_nonneg_left (sub_le_self _ ht) (sigmoid_nonneg _)⟩

/-- The order signal and its derivative can become weak together.
This derivative varies r in both steps, including the initial pulse. -/
theorem derivative (r a c m z : ℝ) :
    HasDerivAt (fun s => gap s a c m z)
      (fresh a c z * (1-sigmoid (r*fresh a c z+c)) * gap r a c m z) r := by
  let x := fresh a c z
  have inner : HasDerivAt (fun s => s*x+c) x r := by
    simpa using (((hasDerivAt_id' r).mul_const x).add_const c)
  have outer := ((hasDerivAt_sigmoid _).comp r inner).mul_const (x-tanh (m*x))
  simp only [gap_eq]
  convert outer using 1
  · rfl
  · dsimp only [x]
    ring

/-- Increasing the recurrent gate coefficient strictly increases the local
order contrast even though the activity at the pulse is unchanged. -/
theorem increase (a c : ℝ) {r s m z : ℝ} (hz : 0 < z) (lo : 0 ≤ m)
    (hi : m < 1) (h : r < s) : gap r a c m z < gap s a c m z := by
  have pos := fresh_pos a c hz
  have ht := tanh_bound (mul_nonneg lo pos.le)
  rw [gap_eq, gap_eq]
  apply mul_lt_mul_of_pos_right (sigmoid_strictMono (by linarith [mul_lt_mul_of_pos_right h pos]))
  exact sub_pos.mpr (ht.trans_lt (by simpa using mul_lt_mul_of_pos_right hi pos))

end
end NERVA.Dynamics.PulseOrder
