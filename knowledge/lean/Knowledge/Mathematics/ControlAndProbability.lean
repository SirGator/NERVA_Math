import Mathlib

/-!
# Feedback, bounds, empirical statistics and noise

Sources / inspiration: MATHLIB, ZENKE, NERVA-CORE.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Mathematics.ControlAndProbability

def clamp (lo hi x : ℝ) : ℝ := max lo (min hi x)

def InBounds (lo hi x : ℝ) : Prop := lo ≤ x ∧ x ≤ hi

def convexStep (α x target : ℝ) : ℝ := (1-α)*x + α*target

def homeostaticStep (α x target : ℝ) : ℝ := x + α*(target-x)

def squaredError (prediction observation : ℝ) : ℝ := (prediction-observation)^2

noncomputable def mean [Fintype I] (x : I → ℝ) : ℝ := (∑ i, x i) / Fintype.card I

noncomputable def centered [Fintype I] (x : I → ℝ) (i : I) : ℝ := x i - mean x

noncomputable def covariance [Fintype I] (x y : I → ℝ) : ℝ := mean (fun i => centered x i * centered y i)

theorem clamp_bounds (lo hi x : ℝ) (h : lo ≤ hi) : InBounds lo hi (clamp lo hi x) := by
  constructor
  · exact le_max_left _ _
  · exact max_le h (min_le_right _ _)

theorem clamp_identity (lo hi x : ℝ) (h : InBounds lo hi x) : clamp lo hi x = x := by
  simp [clamp, min_eq_right h.2, max_eq_right h.1]

theorem convex_step_bounds (α x y lo hi : ℝ) (ha : 0 ≤ α ∧ α ≤ 1) (hx : InBounds lo hi x) (hy : InBounds lo hi y) :
    InBounds lo hi (convexStep α x y) := by
  unfold InBounds convexStep at *
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hx.1),
    mul_nonneg ha.1 (sub_nonneg.mpr hy.1), mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hx.2),
    mul_nonneg ha.1 (sub_nonneg.mpr hy.2)]

theorem homeostasis_error (α x target : ℝ) : homeostaticStep α x target - target = (1-α)*(x-target) := by unfold homeostaticStep; ring

theorem homeostasis_equilibrium (α target : ℝ) : homeostaticStep α target target = target := by simp [homeostaticStep]

theorem square_error_nonnegative (p y : ℝ) : 0 ≤ squaredError p y := by unfold squaredError; positivity

theorem square_error_zero (x : ℝ) : squaredError x x = 0 := by simp [squaredError]

def NoiseRobustTarget (f : ℝ → ℝ) (r ε : ℝ) : Prop := 0 ≤ r ∧ 0 ≤ ε ∧ ∀ x n, |n| ≤ r → |f (x+n)-f x| ≤ ε

def BiasCorrected (actual estimate : ℝ) : Prop := actual - estimate = 0

theorem unbiased_subtraction (a : ℝ) : BiasCorrected a a := by simp [BiasCorrected]

end Knowledge.Mathematics.ControlAndProbability
