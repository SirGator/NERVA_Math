module

public import Research.ActionChoice.Controls

@[expose] public section

/-! LR-0086. Exact arithmetic for a 400-tick external comparison.
No interval estimate or population effect is inferred here. -/
namespace Research.ActionChoice.Gates
open Finset

def fewerBlocks (joint reference : ℕ) :=
  (joint : ℚ)/400 - (reference : ℚ)/400 ≤ -(3/100)

theorem block_threshold (joint reference : ℕ) :
    fewerBlocks joint reference ↔ joint + 12 ≤ reference := by
  unfold fewerBlocks
  have eq : ((joint : ℚ)/400 - (reference : ℚ)/400 ≤ -(3/100)) ↔
      (joint : ℚ)+12 ≤ reference := by constructor <;> intro h <;> linarith
  rw [eq]
  norm_cast

theorem waits_alone :
    fewerBlocks 108 120 ∧ (360:ℚ)/400 ≥ 9/10 ∧ (108:ℚ)/360 = 120/400 := by
  norm_num [fewerBlocks]

/-- If the control has no waits, equal conditional incidence but a
three-point tick advantage requires at least 30% blocked among commands. -/
theorem waiting_floor {p emitted : ℚ} (nonneg : 0 ≤ p) (participation : 360 ≤ emitted)
    (margin : 12 ≤ 400*p - emitted*p) : 3/10 ≤ p := by
  nlinarith [mul_le_mul_of_nonneg_right participation nonneg]

/-- Fixed initial blocked bits. Reachable configurations during one
phase are images of the free bits, even for an arbitrarily large graph. -/
theorem scene_bound {Z : Type*} [DecidableEq Z] (render : (Fin 5 → Bool) → Z) :
    (univ.image render).card ≤ 32 := by
  apply card_image_le.trans
  simp


end Research.ActionChoice.Gates
