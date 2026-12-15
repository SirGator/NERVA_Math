module

public import Research.Temporal.Integration

@[expose] public section

/-! LR-0084. Thresholded subunits sum nearby arrivals before somatic
integration. Single-window, two-stage model. -/
namespace Research.LocalDynamics.Dendrites
open Finset Temporal.Integration

noncomputable def branches {I : Type*} [Fintype I] (x : I → ℝ) (θ : ℝ) :=
  (univ.filter (fun i => θ ≤ x i)).card

theorem charge {I : Type*} [Fintype I] {x : I → ℝ} (nonneg : ∀ i, 0 ≤ x i) (θ : ℝ) :
    (branches x θ : ℝ)*θ ≤ ∑ i, x i := by
  let active := univ.filter (fun i => θ ≤ x i)
  calc
    _ = ∑ _i ∈ active, θ := by simp [active,branches]
    _ ≤ ∑ i ∈ active, x i := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nonneg i)

theorem required {I : Type*} [Fintype I] {x : I → ℝ} (nonneg : ∀ i, 0 ≤ x i)
    {θ : ℝ} (positive : 0 ≤ θ) {m : ℕ} (fire : m ≤ branches x θ) :
    (m:ℝ)*θ ≤ ∑ i, x i :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast fire : (m:ℝ) ≤ branches x θ) positive).trans
    (charge nonneg θ)

/-- Inputs are drawn from a 2-by-2 array. Assign the two diagonal
pairs to distinct branches. Each branch requires both contacts. -/
def paired (i j : Bool) :=
  0 < branches (fun d : Bool => (if i = d then 1 else 0) + (if j = d then 1 else 0)) 2

theorem pair_detector (i j : Bool) : paired i j ↔ i = j := by
  cases i <;> cases j <;>
    simp only [paired, branches, Finset.card_filter, Fintype.sum_bool] <;> norm_num

theorem no_linear_detector :
    ¬∃ (a b : Bool → ℝ) (θ : ℝ), ∀ i j, (θ ≤ a i + b j ↔ i = j) := by
  rintro ⟨a,b,t,h⟩
  have t1 := (h true true).mpr rfl
  have t2 := (h false false).mpr rfl
  have t3 := mt (h true false).mp (by decide)
  have t4 := mt (h false true).mp (by decide)
  linarith

theorem spread_loses :
    ∃ a b : Bool → ℝ, (∑ i, a i) = (∑ i, b i) ∧ branches a 1 = 1 ∧ branches b 1 = 0 := by
  refine ⟨fun i => if i then 1.2 else 0,fun _ => 0.6,?_⟩
  simp only [branches, Finset.card_filter, Fintype.sum_bool]
  norm_num

/-- A nonzero tolerance around a nominal gap must keep the largest
gap inside the temporal coincidence radius of the subunit. -/
theorem robust_gap {a b θ τ g ε : ℝ} (pos : 0 < a) (sub : b < θ)
    (time : 0 < τ) (valid : 0 ≤ g-ε) (jitter : 0 ≤ ε) :
    (∀ t, 0 ≤ t → |t-g| ≤ ε → θ ≤ potential a b t τ) ↔
      g+ε ≤ -τ * Real.log ((θ-b)/a) := by
  constructor
  · intro h
    exact (integration_radius pos sub time).mp
      (h (g+ε) (by linarith) (by rw [abs_le]; constructor <;> linarith))
  · intro safe t _ close
    apply (integration_radius pos sub time).mpr
    exact le_trans (by linarith [(abs_le.mp close).2]) safe

end Research.LocalDynamics.Dendrites
