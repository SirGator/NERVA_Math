import Mathlib

/-!
# Exact mixing rate for a binary Markov transition

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.TwoStateMarkovMixing

noncomputable section

def next (a b p : ℝ) : ℝ := (1-a)*p+b*(1-p)
theorem difference (a b p q : ℝ) : next a b p-next a b q=(1-a-b)*(p-q) := by unfold next; ring
theorem stationary (a b : ℝ) (h : a+b ≠ 0) : next a b (b/(a+b))=b/(a+b) := by unfold next; field_simp; ring
theorem preserves_interval (a b p : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) (hb : b∈Set.Icc (0:ℝ) 1) (hp : p∈Set.Icc (0:ℝ) 1) : next a b p∈Set.Icc (0:ℝ) 1 := by
  rcases ha with ⟨ha0,ha1⟩; rcases hb with ⟨hb0,hb1⟩; rcases hp with ⟨hp0,hp1⟩
  unfold next; constructor
  · positivity
  · nlinarith [mul_nonneg ha0 hp0,mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hp1)]
theorem complete_mixing (a b p q : ℝ) (h : a+b=1) : next a b p=next a b q := by have hd := difference a b p q; nlinarith

end

end Knowledge.Mathematics.TwoStateMarkovMixing
