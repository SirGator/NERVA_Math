import Mathlib

/-!
# Fast/slow storage with bounded interference

Sources / inspiration: BENNA, NERVA-HORIZON, MATHLIB.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.CrossDomain.ConsolidationBounds

def fastStep (α w m p : ℝ) : ℝ := (1-α)*w+α*m+p
def slowStep (β w m : ℝ) : ℝ := (1-β)*m+β*w
def conserved (α β w m : ℝ) : ℝ := β*w+α*m

theorem total_change (α β w m p : ℝ) : conserved α β (fastStep α w m p) (slowStep β w m) = conserved α β w m+β*p := by unfold conserved fastStep slowStep; ring
theorem slow_not_immune (β w m : ℝ) (hb : 0 < β) (h : w < m) : slowStep β w m < m := by unfold slowStep; nlinarith [mul_pos hb (sub_pos.mpr h)]
theorem disagreement (α β w m p : ℝ) : fastStep α w m p-slowStep β w m = (1-α-β)*(w-m)+p := by unfold fastStep slowStep; ring
theorem zero_slow_rate_preserves (w m : ℝ) : slowStep 0 w m = m := by simp [slowStep]
theorem balanced_pressure_preserves_total (α β w m p : ℝ) (h : β*p = 0) : conserved α β (fastStep α w m p) (slowStep β w m) = conserved α β w m := by rw [total_change,h,add_zero]
def SelectiveConsolidationTarget (promote : S → S) (old new : S → ℝ) (s : S) (δ : ℝ) : Prop := old s ≤ old (promote s) ∧ new s+δ ≤ new (promote s)

end Knowledge.CrossDomain.ConsolidationBounds
