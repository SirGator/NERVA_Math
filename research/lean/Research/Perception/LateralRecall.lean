module

public import Research.Conditioning.Mixture

@[expose] public section

/-! LR-0090-A. External cosine comparison of fixed spike vectors.
Additive errors are in the unnormalised response space. An arbitrary
real perturbation need not be a physically attainable spike train. -/

namespace Research.Perception.LateralRecall

open Research.Conditioning.Mixture
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} {x y u v : E} {r : ℝ}

def score (x u : E) := ⟪normalized x,normalized u⟫
def contrast (u v : E) := normalized u - normalized v

/-- Nonempty probe and matching reference, no ties against any rival.
A zero vector maps to zero by the total definition of normalized. -/
def wins (x : E) (ref : J → E) (i : J) : Prop :=
  x ≠ 0 ∧ ref i ≠ 0 ∧ ∀ j, j ≠ i → score x (ref j) < score x (ref i)

def stable (r : ℝ) (x : E) (ref : J → E) (i : J) : Prop :=
  ∀ z : E, ‖z‖ ≤ r → wins (x+z) ref i

theorem silence (ref : J → E) (i : J) : ¬ wins 0 ref i :=
  fun h => h.1 rfl

theorem own_score (active : x ≠ 0) : score x x = 1 := by
  rw [score,real_inner_self_eq_norm_sq,unit active,one_pow]

theorem norm_scale (x : E) {c : ℝ} (pos : 0 < c) : normalized (c • x) = normalized x := by
  rw [normalized,normalized,norm_smul,Real.norm_eq_abs,abs_of_pos pos,
    smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ pos.ne',mul_one]

theorem unchanged (x u : E) {c : ℝ} (pos : 0 < c) : score (c • x) u = score x u := by
  rw [score,score,norm_scale x pos]

theorem score_gap (x u v : E) :
    score x u - score x v = ‖x‖⁻¹ * ⟪x,contrast u v⟫ := by
  rw [score,score,← inner_sub_right,normalized,real_inner_smul_left,contrast]

theorem ranking_iff :
    score x v < score x u ↔ 0 < ⟪x,contrast u v⟫ := by
  by_cases zero : x = 0
  · simp [zero,score,normalized]
  rw [← sub_pos,score_gap,mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr zero))]

theorem nearest_iff (own : u ≠ 0) (other : v ≠ 0) :
    score x v < score x u ↔
      ‖normalized x - normalized u‖^2 < ‖normalized x - normalized v‖^2 := by
  rw [score,score,norm_sub_sq_real,norm_sub_sq_real,unit own,unit other]
  constructor <;> intro h <;> linarith

theorem tied_reference {ref : J → E} {i j : J} (other : j ≠ i)
    (collision : normalized (ref i) = normalized (ref j)) : ¬ wins x ref i := by
  intro hit
  have wrong := hit.2.2 j other
  rw [score,score,collision] at wrong
  exact lt_irrefl _ wrong

/-- Sharp lower support of the closed Euclidean error ball. -/
theorem worst_error (nonneg : 0 ≤ r) (d : E) :
    ∃ z : E, ‖z‖ ≤ r ∧ ⟪z,d⟫ = -(r*‖d‖) := by
  by_cases zero : d = 0
  · exact ⟨0,by simpa using nonneg,by simp [zero]⟩
  refine ⟨(-r) • normalized d,?_,?_⟩
  · simp [norm_smul,unit zero,Real.norm_eq_abs,abs_of_nonneg nonneg]
  · rw [real_inner_smul_left,normalized,real_inner_smul_left,
      real_inner_self_eq_norm_mul_norm,← mul_assoc ‖d‖⁻¹,inv_mul_cancel₀ (norm_ne_zero_iff.mpr zero)]
    ring

theorem all_errors_iff (nonneg : 0 ≤ r) (d : E) :
    (∀ z : E, ‖z‖ ≤ r → 0 < ⟪x+z,d⟫) ↔ r*‖d‖ < ⟪x,d⟫ := by
  constructor
  · intro h
    obtain ⟨z,hz,low⟩ := worst_error nonneg d
    have := h z hz
    rw [inner_add_left,low] at this
    linarith
  · intro margin z hz
    rw [inner_add_left]
    have lower := (abs_le.mp (abs_real_inner_le_norm z d)).1
    have upper := mul_le_mul_of_nonneg_right hz (norm_nonneg d)
    linarith

theorem robust_pair (nonneg : 0 ≤ r) :
    (∀ z : E, ‖z‖ ≤ r → score (x+z) v < score (x+z) u) ↔
      r * ‖contrast u v‖ < ⟪x,contrast u v⟫ := by
  simp only [ranking_iff]
  exact all_errors_iff nonneg _

/-- Any rival can become decisive. An identical normalised rival gives
a zero contrast and makes the strict criterion unsatisfiable. -/
theorem full_margin (nonneg : 0 ≤ r) (ref : J → E) (i : J) (other : ∃ j, j ≠ i) :
    stable r x ref i ↔ ref i ≠ 0 ∧
      ∀ j, j ≠ i → r * ‖contrast (ref i) (ref j)‖ < ⟪x,contrast (ref i) (ref j)⟫ := by
  constructor
  · intro h
    refine ⟨(h 0 (by simpa using nonneg)).2.1,fun j hj => ?_⟩
    exact (robust_pair nonneg).mp fun z hz => (h z hz).2.2 j hj
  · rintro ⟨active,margin⟩ z hz
    have ranking (j : J) (hj : j ≠ i) :=
      (robust_pair nonneg).mpr (margin j hj) z hz
    refine ⟨?_,active,ranking⟩
    obtain ⟨j,hj⟩ := other
    have h := ranking_iff.mp (ranking j hj)
    intro zero
    simp [zero] at h

theorem no_reserve {ref : J → E} {i : J} (weak : ‖x‖ ≤ r) :
    ¬ stable r x ref i := by
  intro h
  have hit := h (-x) (by rwa [norm_neg])
  rw [add_neg_cancel] at hit
  exact silence ref i hit

theorem scaled_reserve {ref : J → E} {i : J} {c : ℝ} (pos : 0 < c)
    (nonneg : 0 ≤ r) (other : ∃ j, j ≠ i) :
    stable (c*r) (c • x) ref i ↔ stable r x ref i := by
  rw [full_margin (mul_nonneg pos.le nonneg) _ _ other,full_margin nonneg _ _ other]
  simp only [mul_assoc,real_inner_smul_left,mul_lt_mul_iff_right₀ pos]

/-- A sufficient comparison when both the query and references change.
Only the sum of two drift bounds must fit the original directed margin. -/
theorem moving_references {u' v' : E}
    (room : ‖x-y‖ * ‖contrast u v‖ + ‖y‖ * ‖contrast u v - contrast u' v'‖ <
      ⟪x,contrast u v⟫) : score y v' < score y u' := by
  have h := real_inner_le_norm (x-y) (contrast u v)
  have k := real_inner_le_norm y (contrast u v - contrast u' v')
  rw [inner_sub_left] at h
  rw [inner_sub_right] at k
  rw [ranking_iff]
  linarith

end
end Research.Perception.LateralRecall
