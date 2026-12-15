module

public import Mathlib

@[expose] public section

/-! Preservation of a measured winner under sequential learning.
Margins are external readouts. They are never presented to the learner. -/
namespace Research.Generalization.MemoryConsolidation

def Safe (margin : ℝ) (budget : List ℝ) : Prop :=
  ∀ drift : List ℝ, List.Forall₂ (fun d b => d ≤ b) drift budget → 0 < margin - drift.sum

theorem drift_bound {drift budget : List ℝ} (h : List.Forall₂ (· ≤ ·) drift budget) :
    drift.sum ≤ budget.sum := by
  induction h with
  | nil => exact le_rfl
  | cons hd _ ih => simpa only [List.sum_cons] using add_le_add hd ih

theorem safe_iff (margin : ℝ) (budget : List ℝ) :
    Safe margin budget ↔ budget.sum < margin := by
  constructor
  · intro h
    have self : List.Forall₂ (· ≤ ·) budget budget := by
      clear h
      induction budget with
      | nil => exact .nil
      | cons _ _ ih => exact .cons le_rfl ih
    exact sub_pos.mp (h budget self)
  · intro h _ hle
    exact sub_pos.mpr ((drift_bound hle).trans_lt h)

/-- Arbitrarily small positive per-observation drift does not buy indefinite
retention when the sequence length is unbounded. -/
theorem no_uniform_horizon (margin : ℝ) {step : ℝ} (positive : 0 < step) :
    ∃ n : ℕ, ¬ Safe margin (List.replicate n step) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (margin / step)
  refine ⟨n, ?_⟩
  rw [safe_iff, List.sum_replicate, nsmul_eq_mul]
  exact not_lt.mpr ((div_lt_iff₀ positive).mp hn).le

theorem protected_winner_can_lose :
    let old := (3 : ℝ)
    let rival := (2 : ℝ)
    rival < old ∧ ¬ (rival + 1 < old) := by norm_num

end Research.Generalization.MemoryConsolidation
