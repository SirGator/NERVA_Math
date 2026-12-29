module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Comparing a prompt substitution with the loss gradient

The interpolation runs from prompt A at 0 to prompt B at 1.
The correct label for A is held fixed in f, the one for B in g.
The derivative observed at B runs in the opposite direction.
-/
@[expose] public section

namespace NERVA.Token.PairedSensitivity
open Real Set
noncomputable section

def effect (f g : ℝ → ℝ) : ℝ := ((f 1 - f 0) + (g 0 - g 1)) / 2

def estimate (df₀ dg₁ : ℝ) : ℝ := (df₀ - dg₁) / 2

/-- Both targets use the same normalization at each input. Even a changing
log partition function cancels from the exact symmetric difference. -/
theorem margins (z x y : ℝ → ℝ) :
    effect (fun t => z t - x t) (fun t => z t - y t) =
      ((x 0 - y 0) + (y 1 - x 1)) / 2 := by
  unfold effect
  ring

/-- Bounding the slope variation across the path is sufficient. Existence
of the endpoint derivatives alone gives no such control. -/
theorem error_bound {f g df dg : ℝ → ℝ} {a b : ℝ}
    (fc : ContinuousOn f (Icc 0 1)) (gc : ContinuousOn g (Icc 0 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (dg t) t)
    (af : ∀ t ∈ Ioo (0:ℝ) 1, |df t - df 0| ≤ a)
    (bg : ∀ t ∈ Ioo (0:ℝ) 1, |dg t - dg 1| ≤ b) :
    |effect f g - estimate (df 0) (dg 1)| ≤ (a+b)/2 := by
  obtain ⟨x, hx, ex⟩ := exists_hasDerivAt_eq_slope f df zero_lt_one fc
    (fun t h => hf t (Ioo_subset_Icc_self h))
  obtain ⟨y, hy, ey⟩ := exists_hasDerivAt_eq_slope g dg zero_lt_one gc
    (fun t h => hg t (Ioo_subset_Icc_self h))
  rw [sub_zero, div_one] at ex ey
  have ha := abs_le.mp (af x hx)
  have hb := abs_le.mp (bg y hy)
  unfold effect estimate
  apply abs_le.mpr
  constructor <;> linarith

/-- A smooth bounded logit with the same value and slope at both ends. -/
def wave (a t : ℝ) : ℝ := sin (a * t * (1-t) * (1-2*t))

theorem bounded (a t : ℝ) : |wave a t| ≤ 1 := abs_sin_le_one _

private theorem endpoint (a t : ℝ) (ht : t = 0 ∨ t = 1) :
    wave a t = 0 ∧ HasDerivAt (wave a) a t := by
  have id := hasDerivAt_id' t
  have d := ((((id.const_mul a).mul (id.const_sub 1)).mul
    ((id.const_mul 2).const_sub 1))).sin
  unfold wave
  rcases ht with rfl | rfl <;> norm_num at d ⊢ <;> exact d

def partition (a t : ℝ) : ℝ := log (exp (wave a t) + 1)

private theorem slope (a t : ℝ) (ht : t = 0 ∨ t = 1) :
    HasDerivAt (partition a) (a / 2) t := by
  obtain ⟨v,d⟩ := endpoint a t ht
  have h := (d.exp.add_const 1).log (by simp [v])
  norm_num [v] at h
  exact h

/-- Genuine two-class softmax losses. For any requested local estimate
both endpoint distributions can coincide, even with bounded logits. -/
theorem arbitrary_estimate (k : ℝ) :
    ∃ f g : ℝ → ℝ, ∃ x : ℝ → ℝ,
      (∀ t, |x t| ≤ 1) ∧
      (∀ t, f t = log (exp (x t) + 1) - x t ∧ g t = log (exp (x t) + 1)) ∧
      f 0 = f 1 ∧ g 0 = g 1 ∧ effect f g = 0 ∧
      HasDerivAt f k 0 ∧ HasDerivAt g (-k) 1 ∧ estimate k (-k) = k := by
  let a := -2*k
  let f := fun t => partition a t - wave a t
  refine ⟨f, partition a, wave a, bounded a, fun t => ⟨rfl,rfl⟩, ?_⟩
  have x := endpoint a 0 (.inl rfl)
  have y := endpoint a 1 (.inr rfl)
  have h : partition a 0 = partition a 1 := by simp [partition,x.1,y.1]
  have h' : f 0 = f 1 := by simp [f,x.1,y.1,h]
  refine ⟨h',h,by simp [effect,h,h'],?_,?_,by unfold estimate; ring⟩
  · have d := (slope a 0 (.inl rfl)).sub x.2
    rwa [show a/2-a=k by dsimp [a]; ring] at d
  · have d := slope a 1 (.inr rfl)
    rwa [show a/2 = -k by dsimp [a]; ring] at d

end
end NERVA.Token.PairedSensitivity
