import Mathlib

/-!
The directed replacement policy requires a positive displacement on the
x axis. The other coordinates can vary. This bound applies to paths made
entirely of edges admitted by that policy.
-/
namespace Research.DirectedTissueGrowth

theorem path_displacement {x : ℕ → ℝ} {displacement : ℝ} (n : ℕ)
    (steps : ∀ i < n, displacement ≤ x (i + 1) - x i) :
    x 0 + (n : ℝ) * displacement ≤ x n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hPrefix := ih (fun i hi => steps i (Nat.lt_succ_of_lt hi))
      have hLast := steps n (Nat.lt_succ_self n)
      calc
        x 0 + ((n + 1 : ℕ) : ℝ) * displacement =
            x 0 + (n : ℝ) * displacement + displacement := by
          push_cast
          ring
        _ ≤ x n + displacement := add_le_add hPrefix le_rfl
        _ ≤ x (n + 1) := by linarith

theorem no_closed_directed_path {x : ℕ → ℝ} {displacement : ℝ}
    (hDisplacement : 0 < displacement) {n : ℕ} (hLength : 0 < n)
    (steps : ∀ i < n, displacement ≤ x (i + 1) - x i) :
    x n ≠ x 0 := by
  have hPath := path_displacement n steps
  have hPositive : 0 < (n : ℝ) * displacement :=
    mul_pos (by exact_mod_cast hLength) hDisplacement
  intro hClosed
  rw [hClosed] at hPath
  linarith

end Research.DirectedTissueGrowth
