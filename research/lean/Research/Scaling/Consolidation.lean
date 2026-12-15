module

public import Mathlib
public import Research.Perception.ContinualGeneralization
public import Research.Perception.MemoryConsolidationDynamics

@[expose] public section

/-! LR-0074 · NSCRD. Retention bounds and local interpolation with a bounded fast trace. -/
namespace Research.Scaling.Consolidation

theorem retention {K : Type*} [DecidableEq K] (a b p : Finset K)
    (ha : a ⊆ p) (hb : b ⊆ p) :
    (a ∩ b).card ∈ Set.Icc (a.card+b.card-p.card) (min a.card b.card) := by
  have := Research.Perception.ContinualGeneralization.retained_sharp a b p ha hb
  exact ⟨by omega, le_min (Finset.card_le_card Finset.inter_subset_left)
                           (Finset.card_le_card Finset.inter_subset_right)⟩

noncomputable def slow (s f r : ℝ) := (1-r)*s+r*f

theorem weight_box (s f r : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hf : f ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    slow s f r ∈ Set.Icc (0:ℝ) 1 := by
  have a : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  exact ⟨add_nonneg (mul_nonneg a hs.1) (mul_nonneg hr.1 hf.1), by
    unfold slow
    nlinarith [mul_le_mul_of_nonneg_left hs.2 a, mul_le_mul_of_nonneg_left hf.2 hr.1]⟩

theorem gap (s f r : ℝ) : slow s f r - f = (1-r)*(s-f) := by unfold slow; ring

theorem overwrite (n : ℕ) : ∃ f : Fin n → Fin n → Bool,
    Function.Injective f ∧ (∀ i, (fun _ : Fin n => false) ≠ f i) := by
  classical
  refine ⟨fun i j => decide (i = j), ?_, ?_⟩
  · intro i j h
    simpa using (congrFun h j)
  · intro i e
    simpa using (congrFun e i)

end Research.Scaling.Consolidation
