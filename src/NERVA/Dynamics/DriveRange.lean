import Mathlib
import NERVA.Dynamics.SourceTransfer
import NERVA.Dynamics.CellSelectivity

/-!
# Range of the signal from a receptor in a locally grown circuit

The same soft routing is used on both layers. The first projection
is divided by the nominal release. The inner cells remain on the
strictly increasing branch. These are statements about fixed paths,
independent of how the paths or gains were learned.
-/
namespace NERVA.Dynamics.DriveRange
open Real
noncomputable section

def output := SourceTransfer.signal 2 (-1/2)

theorem slope (x : ℝ) :
    HasDerivAt output (sigmoid (2 - x/2) * (1 - x/2 * (1 - sigmoid (2 - x/2)))) x := by
  convert SourceTransfer.derivative 2 (-1/2) x using 1
  · rfl
  · ring_nf

theorem nominal : output 4 = 2 := by
  norm_num [output, SourceTransfer.signal, sigmoid]

theorem stationary : HasDerivAt output 0 4 := by
  convert slope 4 using 1
  norm_num [sigmoid]

theorem rising : StrictMonoOn output (Set.Iic 4) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic (4 : ℝ))
  · exact fun x _ => (slope x).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [(slope x).deriv]
  apply mul_pos (sigmoid_pos _)
  have above : (1:ℝ)/2 < sigmoid (2 - x/2) := by
    have h := sigmoid_lt (show 0 < 2 - x/2 by linarith)
    norm_num [sigmoid] at h ⊢
    exact h
  nlinarith [sigmoid_lt_one (2-x/2)]

theorem falling : StrictAntiOn output (Set.Ici 4) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (4 : ℝ))
  · exact fun x _ => (slope x).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(slope x).deriv]
  apply mul_neg_of_pos_of_neg (sigmoid_pos _)
  have below : sigmoid (2 - x/2) < (1:ℝ)/2 := by
    have h := sigmoid_lt (show 2 - x/2 < 0 by linarith)
    norm_num [sigmoid] at h ⊢
    exact h
  nlinarith

theorem bound (x : ℝ) : output x ≤ 2 := by
  rw [← nominal]
  rcases le_total x 4 with h|h
  · exact rising.monotoneOn h (show (4:ℝ) ≤ 4 from le_rfl) h
  · exact falling.antitoneOn (show (4:ℝ) ≤ 4 from le_rfl) h h

private theorem left : 9/5 ≤ output (14/5) := by
  have t := Real.exp_bound (x := -(3/5)) (by norm_num) (n:=4) (by decide)
  have h := (abs_le.mp t).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  change _ ≤ (14/5) * (1 + exp (-(2 + -1/2 * (14/5))))⁻¹
  rw [show -(2 + -1/2 * (14/5:ℝ)) = -(3/5) by norm_num, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

private theorem right : 9/5 ≤ output (26/5) := by
  have t := Real.exp_bound (x := 3/5) (by norm_num) (n:=4) (by decide)
  have h := (abs_le.mp t).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  change _ ≤ (26/5) * (1 + exp (-(2 + -1/2 * (26/5))))⁻¹
  rw [show -(2 + -1/2 * (26/5:ℝ)) = 3/5 by norm_num, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

/-- Includes the continuum between grid points. -/
theorem envelope {x : ℝ} (lo : 7/10 ≤ x) (hi : x ≤ 13/10) :
    9/10 ≤ output (4*x) / output 4 ∧ output (4*x) / output 4 ≤ 1 := by
  have h : 9/5 ≤ output (4*x) := by
    rcases le_total (4*x) 4 with l|r
    · exact left.trans (rising.monotoneOn (show 14/5 ≤ (4:ℝ) by norm_num) l (by linarith))
    · exact right.trans (falling.antitoneOn r (show (4:ℝ) ≤ 26/5 by norm_num) (by linarith))
  rw [nominal]
  constructor <;> linarith [bound (4*x)]

/-- The responses before the output ReLU are ordered whenever all active
afferents are excitatory and the inner activities stay below the peak. -/
theorem excitatory_order {ι : Type} (cells : Finset ι) (w u v : ι → ℝ)
    (pos : ∀ i ∈ cells, 0 ≤ w i) (ordered : ∀ i ∈ cells, u i ≤ v i)
    (small : ∀ i ∈ cells, v i ≤ 4) :
    max 0 (∑ i ∈ cells, w i * output (u i)) ≤
      max 0 (∑ i ∈ cells, w i * output (v i)) := by
  apply max_le_max le_rfl
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (rising.monotoneOn ((ordered i hi).trans (small i hi)) (small i hi) (ordered i hi)) (pos i hi)

/-- The gate alone cannot invert the order of the single and double
stimuli in an excitatory circuit satisfying these hypotheses. -/
theorem no_exc_separator {ι : Type} (cells : Finset ι) (w r a b c : ι → ℝ)
    (pos : ∀ i ∈ cells, 0 ≤ w i)
    (ra : ∀ i ∈ cells, r i ≤ a i) (bc : ∀ i ∈ cells, b i ≤ c i)
    (sa : ∀ i ∈ cells, a i ≤ 4) (sc : ∀ i ∈ cells, c i ≤ 4) :
    let read := fun x : ι → ℝ => max 0 (∑ i ∈ cells, w i * output (x i))
    ¬ CellSelectivity.separates (read r) (read a) (read b) (read c) :=
  CellSelectivity.common_order (Or.inl
    ⟨excitatory_order cells w r a pos ra sa, excitatory_order cells w b c pos bc sc⟩)

end
end NERVA.Dynamics.DriveRange
