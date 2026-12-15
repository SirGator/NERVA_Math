module

public import Mathlib

@[expose] public section

/-! LR-0078. Reduced membrane readout in a single decision window.
All variables are potentials in units of the threshold. Inhibition is
a measured effect, never a controller receiving task labels. -/
namespace Research.Selectivity.LocalCompetition

def selective (own other threshold : ℝ) : Prop := threshold ≤ own ∧ other < threshold

/-- Distinct local perturbations of two responses may include increases. -/
theorem margins (a b θ u v : ℝ) :
    selective (a-u) (b-v) θ ↔ u ≤ a-θ ∧ b-θ < v := by
  unfold selective
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem shared_inhibition (a b θ : ℝ) :
    (∃ h : ℝ, 0 ≤ h ∧ selective (a-h) (b-h) θ) ↔ θ ≤ a ∧ b < a := by
  simp only [margins]
  constructor
  · rintro ⟨h,_,_,_⟩
    constructor <;> linarith
  · rintro ⟨ha,hb⟩
    exact ⟨a-θ,by linarith,le_rfl,by linarith⟩

/-- A single inhibition level shared between an old A cell and an
emerging B cell must fit both margins, with a strict rejection bound. -/
theorem retention_and_acquisition (a b c d θ : ℝ) :
    (∃ h : ℝ, 0 ≤ h ∧ selective (a-h) (b-h) θ ∧ selective (c-h) (d-h) θ) ↔
      θ ≤ min a c ∧ max b d < min a c := by
  simp only [margins,le_min_iff,max_lt_iff,lt_min_iff]
  constructor
  · rintro ⟨h,h0,⟨ha,hb⟩,hc,hd⟩
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  · rintro ⟨⟨ha,hc⟩,⟨ba,bc⟩,da,dc⟩
    have ok : θ ≤ min a c := le_min ha hc
    have left := min_le_left a c
    have right := min_le_right a c
    have rejectB : b < min a c := lt_min ba da
    have rejectD : d < min a c := lt_min bc dc
    refine ⟨min a c - θ,?_,⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem separate_only :
    (∃ h : ℝ, 0 ≤ h ∧ selective (2-h) (1.5-h) 1) ∧
    (∃ k : ℝ, 0 ≤ k ∧ selective (1.2-k) (1.1-k) 1) ∧
    ¬ ∃ h : ℝ, 0 ≤ h ∧ selective (2-h) (1.5-h) 1 ∧ selective (1.2-h) (1.1-h) 1 := by
  rw [retention_and_acquisition,shared_inhibition,shared_inhibition]
  norm_num

theorem suppression_only {a b θ u v : ℝ} (low : a < θ) (nonneg : 0 ≤ u) :
    ¬ selective (a-u) (b-v) θ := by
  rintro ⟨fire,_⟩
  linarith

theorem uniform_ceiling {a b θ : ℝ} (coactive : θ ≤ b) (cap : ℝ) :
    ¬ selective (min a cap) (min b cap) θ := by
  rintro ⟨fire,silent⟩
  exact silent.not_ge (le_min coactive (le_min_iff.mp fire).2)

end Research.Selectivity.LocalCompetition
