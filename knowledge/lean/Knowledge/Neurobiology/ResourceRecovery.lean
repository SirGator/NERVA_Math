import Mathlib

/-!
# Vesicle-like depletion and recovery equilibrium

Sources / inspiration: MATHLIB, SHORTTERM.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.ResourceRecovery

def release (u x : ℝ) : ℝ := u*x
def recover (ρ x : ℝ) : ℝ := x+ρ*(1-x)
def cycle (u ρ x : ℝ) : ℝ := recover ρ (x-release u x)
theorem cycle_affine (u ρ x : ℝ) : cycle u ρ x=(1-ρ)*(1-u)*x+ρ := by unfold cycle recover release; ring
theorem cycle_difference (u ρ x y : ℝ) : cycle u ρ x-cycle u ρ y=(1-ρ)*(1-u)*(x-y) := by rw [cycle_affine,cycle_affine]; ring
theorem no_release_full_fixed (ρ : ℝ) : cycle 0 ρ 1=1 := by unfold cycle recover release; ring
theorem complete_recovery (u x : ℝ) : cycle u 1 x=1 := by unfold cycle recover release; ring
theorem cycle_fixed_formula (u ρ : ℝ) (h : 1-(1-ρ)*(1-u) ≠ 0) : cycle u ρ (ρ/(1-(1-ρ)*(1-u)))=ρ/(1-(1-ρ)*(1-u)) := by rw [cycle_affine]; field_simp [h]; ring
def ResourceOperatingTarget (u ρ x : ℝ) : Prop := 0≤release u x ∧ release u x≤x ∧ cycle u ρ x≤1

end Knowledge.Neurobiology.ResourceRecovery
