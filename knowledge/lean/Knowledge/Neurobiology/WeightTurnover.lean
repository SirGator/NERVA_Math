import Mathlib

/-!
# Structural turnover and preservation by replacement

Sources / inspiration: MATHLIB, ENGRAM, NERVA-HORIZON.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.WeightTurnover

noncomputable section

def replace (s : ℝ × ℝ) (amount : ℝ) : ℝ × ℝ := (s.1-amount,s.2+amount)
def mass (s : ℝ × ℝ) : ℝ := s.1+s.2
theorem conserved_total (s : ℝ × ℝ) (a : ℝ) : mass (replace s a)=mass s := by unfold mass replace; ring
theorem full_transfer (w : ℝ) : replace (w,0) w=(0,w) := by simp [replace]
theorem nonnegative_transfer (s : ℝ × ℝ) (a : ℝ) (ha : 0≤a) (hb : a ≤ s.1) (hs : 0 ≤ s.2) : 0≤(replace s a).1 ∧ 0≤(replace s a).2 := by simp [replace]; constructor <;> linarith
def FunctionalTurnoverTarget (read : ℝ × ℝ → Y) : Prop := ∀ s a, read (replace s a)=read s

end

end Knowledge.Neurobiology.WeightTurnover
