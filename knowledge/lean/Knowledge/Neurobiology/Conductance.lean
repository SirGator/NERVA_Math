import Mathlib

/-!
# Conductance-based currents, reversal and passive membrane models

Sources / inspiration: DEGENERACY, DENDRITES.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.Conductance

def current (g reversal v : ℝ) : ℝ := g*(reversal-v)
def totalCurrent (ge ee gi ei v : ℝ) : ℝ := current ge ee v+current gi ei v
noncomputable def equilibrium (ge ee gi ei : ℝ) : ℝ := (ge*ee+gi*ei)/(ge+gi)
def membraneStep (η ge ee gi ei v : ℝ) : ℝ := v+η*totalCurrent ge ee gi ei v

theorem reversal_zero (g e : ℝ) : current g e e = 0 := by simp [current]
theorem positive_drive (g e v : ℝ) (hg : 0 < g) (h : v < e) : 0 < current g e v := mul_pos hg (sub_pos.mpr h)
theorem negative_drive (g e v : ℝ) (hg : 0 < g) (h : e < v) : current g e v < 0 := mul_neg_of_pos_of_neg hg (sub_neg.mpr h)
theorem total_expansion (ge ee gi ei v : ℝ) : totalCurrent ge ee gi ei v = ge*ee+gi*ei-(ge+gi)*v := by unfold totalCurrent current; ring
theorem equilibrium_zero (ge ee gi ei : ℝ) (h : ge+gi ≠ 0) : totalCurrent ge ee gi ei (equilibrium ge ee gi ei) = 0 := by rw [total_expansion]; unfold equilibrium; field_simp [h] <;> ring
theorem membrane_difference (η ge ee gi ei x y : ℝ) : membraneStep η ge ee gi ei x - membraneStep η ge ee gi ei y = (1-η*(ge+gi))*(x-y) := by unfold membraneStep totalCurrent current; ring
def ShuntingSelectivityHypothesis (baseline modulated : ℝ) : Prop := modulated < baseline

end Knowledge.Neurobiology.Conductance
