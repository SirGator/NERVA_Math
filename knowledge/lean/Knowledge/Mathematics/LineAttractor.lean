import Mathlib

/-!
# Neutral memory coordinate with transverse relaxation

Sources / inspiration: MATHLIB, LINE-ATTRACTOR.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.LineAttractor

noncomputable section

def step (q : ℝ) (s : ℝ × ℝ) : ℝ × ℝ := (s.1,q*s.2)
def run (q : ℝ) (s : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => s
  | n+1 => step q (run q s n)
theorem run_formula (q : ℝ) (s : ℝ × ℝ) (n : ℕ) : run q s n=(s.1,q^n*s.2) := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run,ih]; simp only [step,pow_succ]; congr 1; ring
theorem line_fixed (q m : ℝ) : step q (m,0)=(m,0) := by simp [step]
theorem fixed_requires_line (q : ℝ) (s : ℝ × ℝ) (hq : q ≠ 1) (h : step q s=s) : s.2=0 := by
  have h2 := congrArg Prod.snd h
  change q*s.2=s.2 at h2
  have hz : (q-1)*s.2=0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hq)
theorem memory_exact (q : ℝ) (s : ℝ × ℝ) (n : ℕ) : (run q s n).1=s.1 := by rw [run_formula]
theorem transverse_bound (q : ℝ) (s : ℝ × ℝ) (n : ℕ) : |(run q s n).2|=|q|^n*|s.2| := by rw [run_formula]; simp [abs_mul,abs_pow]

end

end Knowledge.Mathematics.LineAttractor
