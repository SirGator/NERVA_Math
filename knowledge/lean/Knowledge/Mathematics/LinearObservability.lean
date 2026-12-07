import Mathlib

/-!
# Observation kernels and invisible linear directions

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Mathematics.LinearObservability

variable {V Y : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
def Invisible (C : V →ₗ[ℝ] Y) (v : V) : Prop := C v = 0
def Distinguishable (C : V →ₗ[ℝ] Y) (x y : V) : Prop := C x ≠ C y
def orbit (A : V →ₗ[ℝ] V) (x : V) : ℕ → V
  | 0 => x
  | n+1 => A (orbit A x n)
def Unobservable (A : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] Y) (v : V) : Prop := ∀ n, C (orbit A v n) = 0
theorem invisible_shift (C : V →ₗ[ℝ] Y) (x v : V) (h : Invisible C v) : C (x+v) = C x := by rw [map_add,h]; simp
theorem invisible_add (C : V →ₗ[ℝ] Y) (v w : V) (h : Invisible C v) (k : Invisible C w) : Invisible C (v+w) := by unfold Invisible at *; simp [h,k]
theorem invisible_scale (C : V →ₗ[ℝ] Y) (v : V) (a : ℝ) (h : Invisible C v) : Invisible C (a • v) := by unfold Invisible at *; simp [h]
theorem orbit_add (A : V →ₗ[ℝ] V) (x y : V) (n : ℕ) : orbit A (x+y) n = orbit A x n + orbit A y n := by induction n with | zero => rfl | succ n ih => simp only [orbit,ih,map_add]
theorem unobservable_shift (A : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] Y) (x v : V) (h : Unobservable A C v) (n : ℕ) : C (orbit A (x+v) n) = C (orbit A x n) := by rw [orbit_add,map_add,h n,add_zero]
def FullObservabilityTarget (A : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] Y) : Prop := ∀ v, Unobservable A C v → v = 0

end Knowledge.Mathematics.LinearObservability
