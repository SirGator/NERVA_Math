import Mathlib

/-!
# Linear response, observation and null directions

Sources / inspiration: MATHLIB, HOPFIELD.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Mathematics.LinearSystems

def superpose (f : V → W) [Add V] [Add W] : Prop := ∀ x y, f (x+y) = f x + f y
def NullDirection [Add V] (f : V → W) (v : V) : Prop := ∀ x, f (x+v) = f x
def Observable [Zero W] (f : V → W) : Prop := Function.Injective f
def impulse (a : ℝ) (n : ℕ) : ℝ := a^n
def gainStep (a b x u : ℝ) : ℝ := a*x+b*u
def twoStep (a b x u v : ℝ) : ℝ := gainStep a b (gainStep a b x u) v

theorem two_step_expansion (a b x u v : ℝ) : twoStep a b x u v = a^2*x+a*b*u+b*v := by unfold twoStep gainStep; ring
theorem zero_input_gain (a b x : ℝ) : gainStep a b x 0 = a*x := by simp [gainStep]
theorem zero_coupling_ignores_input (a x u v : ℝ) : gainStep a 0 x u = gainStep a 0 x v := by simp [gainStep]
theorem linear_null_direction (f : ℝ → ℝ) (h : superpose f) (v : ℝ) (hv : f v = 0) : NullDirection f v := by intro x; rw [h x v, hv, add_zero]
theorem null_direction_not_injective (f : ℝ → W) (v : ℝ) (hv : v ≠ 0) (h : NullDirection f v) : ¬ Function.Injective f := by intro hi; apply hv; simpa using hi (h 0)
theorem additive_composition (f : ℝ → ℝ) (g : ℝ → ℝ) (hf : superpose f) (hg : superpose g) : superpose (g ∘ f) := by intro x y; simp [Function.comp_def, hf, hg]
def ObservabilityHorizonTarget (f : S → S) (read : S → Y) (run : (S → S) → ℕ → S → S) (n : ℕ) : Prop := ∀ x y, (∀ k ≤ n, read (run f k x) = read (run f k y)) → x = y

end Knowledge.Mathematics.LinearSystems
