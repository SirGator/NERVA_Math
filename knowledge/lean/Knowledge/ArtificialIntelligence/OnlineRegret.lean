import Mathlib

/-!
# Cumulative performance and comparator-dependent regret

Sources / inspiration: MATHLIB, PLASTICITY.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ArtificialIntelligence.OnlineRegret

open Finset
def cumulative (loss : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, loss t
def regret (loss baseline : ℕ → ℝ) (T : ℕ) : ℝ := cumulative loss T-cumulative baseline T
noncomputable def averageRegret (loss baseline : ℕ → ℝ) (T : ℕ) : ℝ := regret loss baseline T / T
theorem regret_zero (loss baseline : ℕ → ℝ) (h : loss=baseline) (T : ℕ) : regret loss baseline T=0 := by simp [regret,h]
theorem regret_succ (loss baseline : ℕ → ℝ) (T : ℕ) : regret loss baseline (T+1)=regret loss baseline T+loss T-baseline T := by simp only [regret,cumulative,Finset.sum_range_succ]; ring
theorem regret_chain (a b c : ℕ → ℝ) (T : ℕ) : regret a c T=regret a b T+regret b c T := by unfold regret; ring
theorem dominated_regret (a b : ℕ → ℝ) (h : ∀ t, a t ≤ b t) (T : ℕ) : regret a b T ≤ 0 := by unfold regret cumulative; exact sub_nonpos.mpr (Finset.sum_le_sum (fun t _ => h t))
def SublinearRegretTarget (a b : ℕ → ℝ) : Prop := Filter.Tendsto (averageRegret a b) Filter.atTop (nhds 0)
def ComparatorFairnessTarget (budget : M → ℕ) (learner comparator : M) : Prop := budget comparator ≤ budget learner

end Knowledge.ArtificialIntelligence.OnlineRegret
