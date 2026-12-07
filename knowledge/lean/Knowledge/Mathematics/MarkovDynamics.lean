import Mathlib

/-!
# Finite stochastic kernels and distribution preservation

Sources / inspiration: MATHLIB, FADING.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Mathematics.MarkovDynamics

open Finset

def Distribution [Fintype S] (p : S → ℝ) : Prop := (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1
def Stochastic [Fintype S] (K : S → S → ℝ) : Prop := ∀ s, Distribution (K s)
def push [Fintype S] (K : S → S → ℝ) (p : S → ℝ) (t : S) : ℝ := ∑ s, p s * K s t
def Stationary [Fintype S] (K : S → S → ℝ) (p : S → ℝ) : Prop := Distribution p ∧ push K p = p
def Absorbing (K : S → S → ℝ) (s : S) : Prop := K s s = 1 ∧ ∀ t, t ≠ s → K s t = 0
theorem push_nonneg [Fintype S] (K : S → S → ℝ) (p : S → ℝ) (hk : Stochastic K) (hp : Distribution p) (t : S) : 0 ≤ push K p t := by unfold push; exact sum_nonneg (fun s _ => mul_nonneg (hp.1 s) ((hk s).1 t))
theorem push_mass [Fintype S] (K : S → S → ℝ) (p : S → ℝ) (hk : Stochastic K) : ∑ t, push K p t = ∑ s, p s := by
  unfold push
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum, (hk s).2, mul_one]
theorem push_distribution [Fintype S] (K : S → S → ℝ) (p : S → ℝ) (hk : Stochastic K) (hp : Distribution p) : Distribution (push K p) := ⟨push_nonneg K p hk hp, (push_mass K p hk).trans hp.2⟩
def MixingTarget [Fintype S] (K : S → S → ℝ) : Prop := ∃ p, Stationary K p ∧ ∀ q, Stationary K q → q = p
def MetastabilityTarget (escape : ℕ → ℝ) (δ : ℝ) (T : ℕ) : Prop := 0 ≤ δ ∧ ∀ t ≤ T, escape t ≤ δ

end Knowledge.Mathematics.MarkovDynamics
