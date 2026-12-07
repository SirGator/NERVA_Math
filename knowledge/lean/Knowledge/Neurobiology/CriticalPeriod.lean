import Mathlib

/-!
# Development-dependent learning gains without permanent freezing

Sources / inspiration: MATHLIB, CRITICAL-PERIOD.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Neurobiology.CriticalPeriod

noncomputable def gain (age duration early late : ℝ) : ℝ := if age < duration then early else late
noncomputable def learn (age duration early late w pressure : ℝ) : ℝ := w+gain age duration early late*pressure
theorem early_gain (a d e l : ℝ) (h : a < d) : gain a d e l = e := by simp [gain,h]
theorem late_gain (a d e l : ℝ) (h : d ≤ a) : gain a d e l = l := by simp [gain,not_lt.mpr h]
theorem adult_still_plastic (a d e l w p : ℝ) (h : d ≤ a) (hl : 0 < l) (hp : 0 < p) : w < learn a d e l w p := by unfold learn; rw [late_gain a d e l h]; nlinarith [mul_pos hl hp]
theorem zero_late_gain_freezes (a d e w p : ℝ) (h : d ≤ a) : learn a d e 0 w p = w := by simp [learn,gain,not_lt.mpr h]
def EndogenousCriticalPeriodTarget (state : ℕ → S) (gate : S → ℝ) (lo hi : ℝ) : Prop := (∃ t, hi ≤ gate (state t)) ∧ ∀ t, lo ≤ gate (state t)

end Knowledge.Neurobiology.CriticalPeriod
