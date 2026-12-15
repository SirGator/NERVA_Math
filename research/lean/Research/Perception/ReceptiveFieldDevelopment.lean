module

public import Mathlib

@[expose] public section

/-! LR-0073. Lateral inhibitory responses and bounded local adaptation. -/
namespace Research.Perception.ReceptiveFieldDevelopment

noncomputable def drive (centre surround : ℝ) := centre * (1 - 24/25 * surround)

theorem graded (c : ℝ) (hc : 0 < c) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    c / 25 ≤ drive c s ∧ drive c s ≤ c := by
  unfold drive
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hs.2 hc.le, mul_nonneg hc.le hs.1]

noncomputable def update (w a goal : ℝ) := w + a * (goal - w)

theorem contact_bound {w a goal : ℝ} (hw : w ∈ Set.Icc (1/2:ℝ) (3/2))
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hg : goal ∈ Set.Icc (1/2:ℝ) (3/2)) :
    update w a goal ∈ Set.Icc (1/2:ℝ) (3/2) := by
  unfold update
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hg.1 ha.1,
      mul_le_mul_of_nonneg_left hw.1 (sub_nonneg.mpr ha.2)]
  · nlinarith [mul_le_mul_of_nonneg_left hg.2 ha.1,
      mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.mpr ha.2)]

/-- A positive signal at every point does not guarantee distinct currents. -/
theorem convergence_collision (s : ℝ) :
    drive 1 s + drive (1/4) s = drive (1/2) s + drive (3/4) s := by
  unfold drive
  ring

/-- Total unweighted current over a binary tree of complementary gates. -/
noncomputable def transmitted : List ℝ → ℝ → ℝ
  | [], x => x
  | g :: gs, x => transmitted gs (x*g) + transmitted gs (x*(1-g))

theorem split_conserves (gs : List ℝ) (x : ℝ) : transmitted gs x = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [transmitted, ih, ih]
    ring

variable {B : Type*} [Fintype B]

noncomputable def current (w activity : B → ℝ) := ∑ b, w b * activity b

/-- Aligned routes at two locations have equal totals for *every* possible
input exactly when the effective weights coincide branch by branch. -/
theorem aligned_iff (u v : B → ℝ) :
    (∀ x, current u x = current v x) ↔ u = v := by
  classical
  constructor
  · intro h
    funext j
    simpa [current] using h (fun i => if i = j then 1 else 0)
  · rintro rfl x
    rfl

theorem drift_bound (u v x : B → ℝ) (ε : ℝ)
    (bound : ∀ b, |u b - v b| ≤ ε) (pos : ∀ b, 0 ≤ x b) :
    |current u x - current v x| ≤ ε * ∑ b, x b := by
  unfold current
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro b _
  rw [← sub_mul, abs_mul, abs_of_nonneg (pos b)]
  exact mul_le_mul_of_nonneg_right (bound b) (pos b)

end Research.Perception.ReceptiveFieldDevelopment
