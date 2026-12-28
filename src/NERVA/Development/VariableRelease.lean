import NERVA.Development.Recovery

/-!
# Relative correction in a window with nonconstant receptor release

Use the sum of all samples and a regularizer equal to the sample count
times the regularizer on a mean. Exact zeros add neither drive nor energy.
Positive background is included, so a valid lower bound may be small.
-/
namespace NERVA.Development.VariableRelease
open NERVA.Development.Recovery
noncomputable section

variable {ι : Type} (s : Finset ι) (x : ι → ℝ)

def energy := ∑ i ∈ s, x i ^ 2

def share (δ : ℝ) := energy s x / (energy s x + δ)

def update (w δ : ℝ) :=
  w + (∑ i ∈ s, x i * correction (w * x i)) / (energy s x + δ)

/-- The input strengths need only share an interval of equilibrium
weights. No probability distribution or order of samples is required. -/
def supports (a b : ℝ) : Prop :=
  ∀ i ∈ s, 0 ≤ x i ∧ (x i = 0 ∨ (a * x i ≤ 4 ∧ 4 ≤ b * x i))

variable {s x} {a b w δ : ℝ}

theorem coefficients (hw : 0 ≤ w) (hδ : 0 < δ) (hx : supports s x a b) :
    ∃ r : ℝ, r ∈ Set.Icc (share s x δ / 8) (3 * share s x δ / 8) ∧
      w + r*(a-w) ≤ update s x w δ ∧ update s x w δ ≤ w + r*(b-w) := by
  have point (i : ι) : ∃ c : ℝ, c ∈ Set.Icc (1/8) (3/8) ∧
      (i ∈ s → correction (w*x i) = c*(4-w*x i)) := by
    by_cases h : i ∈ s
    · obtain ⟨c, hc, eq⟩ := factor (mul_nonneg hw (hx i h).1)
      exact ⟨c,hc,fun _ => eq⟩
    · exact ⟨1/8, ⟨le_rfl, by norm_num⟩, fun hin => (h hin).elim⟩
  choose c bounds eq using point
  have en : 0 ≤ energy s x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have den := add_pos_of_nonneg_of_pos en hδ
  let R := ∑ i ∈ s, (x i)^2 * c i
  have low : energy s x * (1/8) ≤ R := by
    unfold energy
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bounds i).1 (sq_nonneg _)
  have high : R ≤ energy s x * (3/8) := by
    unfold energy
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bounds i).2 (sq_nonneg _)
  have each (i : ι) (hi : i ∈ s) :
      (x i)^2*c i*(a-w) ≤ x i * correction (w*x i) ∧
      x i * correction (w*x i) ≤ (x i)^2*c i*(b-w) := by
    rw [eq i hi]
    obtain ⟨h, z|⟨l,u⟩⟩ := hx i hi
    · simp [z]
    have nonneg := mul_nonneg h (show 0 ≤ c i by linarith [(bounds i).1])
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left l nonneg,
      mul_le_mul_of_nonneg_left u nonneg]
  refine ⟨R / (energy s x + δ), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [share, show energy s x / (energy s x + δ) / 8 =
        energy s x * (1/8) / (energy s x + δ) by ring]
    exact div_le_div_of_nonneg_right low den.le
  · rw [share, show 3 * (energy s x / (energy s x + δ)) / 8 =
        energy s x * (3/8) / (energy s x + δ) by ring]
    exact div_le_div_of_nonneg_right high den.le
  · unfold update
    rw [div_mul_eq_mul_div, show R*(a-w) = ∑ i ∈ s, (x i)^2*c i*(a-w) by
      exact Finset.sum_mul ..]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i hi => (each i hi).1) den.le) _
  · unfold update
    rw [div_mul_eq_mul_div, show R*(b-w) = ∑ i ∈ s, (x i)^2*c i*(b-w) by
      exact Finset.sum_mul ..]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i hi => (each i hi).2) den.le) _

def gap (a b w : ℝ) := max 0 (max (a-w) (w-b))

theorem contraction (hw : 0 ≤ w) (hδ : 0 < δ) (hx : supports s x a b) :
    gap a b (update s x w δ) ≤ (1-share s x δ/8) * gap a b w := by
  obtain ⟨r,⟨rlo,rhi⟩,lo,hi⟩ := coefficients hw hδ hx
  have en : 0 ≤ energy s x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have bound : share s x δ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have g : 0 ≤ gap a b w := le_max_left ..
  have h : 0 ≤ 1 - r := by linarith
  have left : a-w ≤ gap a b w := (le_max_left ..).trans (le_max_right ..)
  have right : w-b ≤ gap a b w := (le_max_right ..).trans (le_max_right ..)
  apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_sub_left rlo 1) g)
  refine max_le (mul_nonneg h g) (max_le ?_ ?_)
  · linarith [mul_le_mul_of_nonneg_left left h]
  · linarith [mul_le_mul_of_nonneg_left right h]

theorem invariant (hw : w ∈ Set.Icc a b) (ha : 0 ≤ a)
    (hδ : 0 < δ) (hx : supports s x a b) :
    update s x w δ ∈ Set.Icc a b := by
  have h := contraction (ha.trans hw.1) hδ hx
  rw [show gap a b w = 0 from max_eq_left (max_le
    (sub_nonpos.mpr hw.1) (sub_nonpos.mpr hw.2)), mul_zero] at h
  obtain ⟨l,u⟩ := max_le_iff.mp (max_le_iff.mp h).2
  exact ⟨sub_nonpos.mp l, sub_nonpos.mp u⟩

end
end NERVA.Development.VariableRelease
