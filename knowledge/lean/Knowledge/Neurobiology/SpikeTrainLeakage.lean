import Mathlib

/-!
# Finite train of identical impulses with leak

Sources / inspiration: MATHLIB, FADING, NERVA-CORE.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Neurobiology.SpikeTrainLeakage

noncomputable section

def trace (ρ u : ℝ) : ℕ → ℝ
 | 0 => 0
 | n+1 => ρ*trace ρ u n+u
theorem geometric_identity (ρ u : ℝ) (n : ℕ) : (1-ρ)*trace ρ u n=u*(1-ρ^n) := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
   rw [trace,pow_succ]
   calc
    (1-ρ)*(ρ*trace ρ u n+u)=ρ*((1-ρ)*trace ρ u n)+(1-ρ)*u := by ring
    _ = _ := by rw [ih]; ring
theorem no_leak_accumulation (u : ℝ) (n : ℕ) : trace 1 u n=(n:ℝ)*u := by
  induction n with
  | zero => simp [trace]
  | succ n ih => simp [trace,ih,Nat.cast_succ]; ring
theorem nonnegative_trace (ρ u : ℝ) (hρ : 0≤ρ) (hu : 0≤u) (n : ℕ) : 0≤trace ρ u n := by
  induction n with
  | zero => simp [trace]
  | succ n ih => exact add_nonneg (mul_nonneg hρ ih) hu

end

end Knowledge.Neurobiology.SpikeTrainLeakage
