import Mathlib

/-!
# Perturbation bounds and contraction with disturbances

Sources / inspiration: MATHLIB, FADING.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Mathematics.PerturbedDynamics

def errorEnvelope (q ε e₀ : ℝ) : ℕ → ℝ
  | 0 => e₀
  | n+1 => q * errorEnvelope q ε e₀ n + ε
def ErrorRecurrence (e : ℕ → ℝ) (q ε : ℝ) : Prop := ∀ n, e (n+1) ≤ q * e n + ε
def UniformBound (e : ℕ → ℝ) (B : ℝ) : Prop := ∀ n, e n ≤ B
def boundedNoise (u : ℕ → ℝ) (B : ℝ) : Prop := ∀ n, |u n| ≤ B

theorem envelope_bound (e : ℕ → ℝ) (q ε : ℝ) (hq : 0 ≤ q) (h : ErrorRecurrence e q ε) (n : ℕ) : e n ≤ errorEnvelope q ε (e 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact le_trans (h n) (by simp only [errorEnvelope]; gcongr)
theorem invariant_error_bound (e : ℕ → ℝ) (q ε B : ℝ) (hq : 0 ≤ q) (h : ErrorRecurrence e q ε) (h0 : e 0 ≤ B) (hB : q*B+ε ≤ B) : UniformBound e B := by
  intro n; induction n with
  | zero => exact h0
  | succ n ih => exact le_trans (h n) (le_trans (by gcongr) hB)
theorem stationary_error_radius (q ε : ℝ) (hq : q < 1) : q*(ε/(1-q))+ε = ε/(1-q) := by field_simp [ne_of_gt (sub_pos.mpr hq)] <;> ring
theorem perturbation_triangle (x y z : ℝ) : |x-z| ≤ |x-y|+|y-z| := by
  calc
    |x-z| = |(x-y)+(y-z)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
theorem affine_lipschitz (q b x y : ℝ) : |(q*x+b)-(q*y+b)| = |q| * |x-y| := by rw [← abs_mul]; congr 1; ring
def InputToStateStabilityTarget (e : ℕ → ℝ) (q ε : ℝ) : Prop := ∃ B, 0 ≤ B ∧ UniformBound e B ∧ B ≤ ε/(1-q)

end Knowledge.Mathematics.PerturbedDynamics
