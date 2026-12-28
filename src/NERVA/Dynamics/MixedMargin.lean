module

public import NERVA.Dynamics.CellSelectivity
public import NERVA.Dynamics.Interaction

/-!
# Why mixed responses need not yield four correct decisions

Apply the four-corner decomposition to the difference of two output
currents before a shared monotone activation. The alternating term pays
for both within-group spreads and an offset. This describes the last
transition only and places no restriction on the preceding dynamics.
-/
@[expose] public section

namespace NERVA.Dynamics.MixedMargin

open Real CellSelectivity
noncomputable section

/-- Average difference, with no change of sign for either answer. -/
def offset (a b c d : ℝ) : ℝ := (a+b+c+d)/4

/-- Mean signed margin. Each of the two answers is right twice. -/
def effect (a b c d : ℝ) : ℝ := (a-b-c+d)/4

/-- The non-interaction part required to clear a fixed decision boundary. -/
def cost (a b c d : ℝ) : ℝ :=
  max (|a-d|/2 - offset a b c d) (|b-c|/2 + offset a b c d)

theorem exact_margin (a b c d m : ℝ) :
    (m ≤ a ∧ m ≤ -b ∧ m ≤ -c ∧ m ≤ d) ↔
      m + cost a b c d ≤ effect a b c d := by
  rw [← le_sub_iff_add_le']
  unfold cost
  rw [max_le_iff, sub_le_iff_le_add, ← le_sub_iff_add_le,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
      abs_le, abs_le]
  unfold effect offset
  constructor
  · rintro ⟨_, _, _, _⟩
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cost_nonneg (a b c d : ℝ) : 0 ≤ cost a b c d := by
  unfold cost
  rcases le_total 0 (offset a b c d) with h | h
  · exact le_max_of_le_right (add_nonneg (by positivity) h)
  · exact le_max_of_le_left (sub_nonneg.mpr (h.trans (by positivity)))

/-- Subtract exactly the alternating part of one current. Every main
effect is preserved. The change in margin is independent of the other
currents and may have either sign. -/
theorem remove (a b c d t : ℝ) :
    effect (a-t) (b+t) (c+t) (d-t) = effect a b c d - t ∧
    cost (a-t) (b+t) (c+t) (d-t) = cost a b c d ∧
    (a-t)+(b+t) = a+b ∧ (c+t)+(d-t) = c+d ∧
    (a-t)+(c+t) = a+c ∧ (b+t)+(d-t) = b+d := by
  have hoff : offset (a-t) (b+t) (c+t) (d-t) = offset a b c d := by
    unfold offset
    ring
  refine ⟨?_, ?_, by ring, by ring, by ring, by ring⟩
  · unfold effect
    ring
  · unfold cost
    rw [hoff, show a-t-(d-t) = a-d by ring, show b+t-(c+t) = b-c by ring]

/-- A positive common current margin cannot survive removal of the
entire interaction. A shared strictly increasing activation preserves
the ordering between the two currents. -/
theorem no_additive_solution (a b c d : ℝ) {m : ℝ} (hm : 0 < m) :
    let t := effect a b c d
    ¬ (m ≤ a-t ∧ m ≤ -(b+t) ∧ m ≤ -(c+t) ∧ m ≤ d-t) := by
  intro t h
  have h' := (exact_margin _ _ _ _ _).mp h
  rw [(remove a b c d t).1] at h'
  have := cost_nonneg (a-t) (b+t) (c+t) (d-t)
  dsimp [t] at *
  linarith

/-- A free threshold removes the midpoint penalty but leaves both
within-class spreads. Here the diagonal must be higher. -/
theorem free_gap (a b c d : ℝ) :
    min a d - max b c = 2 * effect a b c d - (|a-d| + |b-c|)/2 := by
  unfold effect
  rcases le_total a d with h | h <;> rcases le_total b c with k | k
  · rw [min_eq_left h, max_eq_right k, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr k)]
    ring
  · rw [min_eq_left h, max_eq_left k, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr k)]
    ring
  · rw [min_eq_right h, max_eq_right k, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr k)]
    ring
  · rw [min_eq_right h, max_eq_left k, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr k)]
    ring

/-- Analytic witness with existing tanh responses. Each cell has the
same positive input weights and a different bias. Neither response
alone admits a threshold. Their signed difference separates perfectly. -/
theorem opposing_tanh {x : ℝ} (hx : 0 < x) :
    ¬ separates (tanh 0) (tanh x) (tanh x) (tanh (2*x)) ∧
    ¬ separates (tanh (-(2*x))) (tanh (-x)) (tanh (-x)) (tanh 0) ∧
    separates (tanh 0 - tanh (-(2*x))) (tanh x - tanh (-x))
      (tanh x - tanh (-x)) (tanh (2*x) - tanh 0) := by
  have h : tanh (2*x) < 2 * tanh x := by
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, ← mul_div_assoc,
        div_lt_div_iff₀ (cosh_pos _) (cosh_pos _), sinh_two_mul, cosh_two_mul]
    have pos := sinh_pos_iff.mpr hx
    have hc : 0 < sinh x * (sinh x)^2 := mul_pos pos (pow_pos pos _)
    linarith
  refine ⟨?_, ?_, Or.inl ?_⟩
  · apply common_order
    exact Or.inl ⟨tanh_increasing.monotone hx.le, tanh_increasing.monotone (by linarith)⟩
  · apply common_order
    exact Or.inl ⟨tanh_increasing.monotone (by linarith), tanh_increasing.monotone (by linarith)⟩
  · rw [tanh_zero, tanh_neg, tanh_neg, zero_sub, neg_neg, sub_zero, max_self, min_self]
    linarith

end
end NERVA.Dynamics.MixedMargin
