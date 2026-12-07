import Mathlib

/-!
# Transient gain without unstable eigenvalues: triangular toy model

Sources / inspiration: MATHLIB, MEMTRACE, FEEDMEM.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Mathematics.TransientAmplification

def step (a k : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (a*x.1+k*x.2,a*x.2)
def response (a k : ℝ) (n : ℕ) : ℝ × ℝ := (step a k)^[n] (0,1)
theorem first_response (a k : ℝ) : response a k 1 = (k,a) := by simp [response,step]
theorem second_response (a k : ℝ) : response a k 2 = (2*a*k,a^2) := by
  simp [response,Function.iterate_succ_apply',step]; constructor <;> ring
theorem initial_amplification (a k : ℝ) (hk : 1 < k) : 1 < (response a k 1).1 := by simpa [first_response] using hk
theorem nilpotent_two (k : ℝ) (x : ℝ × ℝ) : step 0 k (step 0 k x) = (0,0) := by simp [step]
theorem large_transient_and_exact_reset (k : ℝ) (hk : 1 < k) : 1 < (step 0 k (0,1)).1 ∧ step 0 k (step 0 k (0,1)) = (0,0) := ⟨by simpa [step] using hk, nilpotent_two k (0,1)⟩
def LongTransientTarget (a k ε : ℝ) (T : ℕ) : Prop := ∀ n, 0 < n → n ≤ T → ε ≤ |(response a k n).1|

end Knowledge.Mathematics.TransientAmplification
