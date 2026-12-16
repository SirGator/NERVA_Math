module

public import Research.Perception.FunctionalSpecialization
public import Research.Selectivity.LocalCompetition

@[expose] public section

/-! LR-0090-C. A reduced comparison of two competing ensembles. Shared
drive is already measured at the two receivers. A local transfer between
two afferents changes their weights while keeping their sum fixed. -/
namespace Research.Perception.EnsembleCompetition

open Selectivity.LocalCompetition

/-- In both presentations the first listed receiver is the intended one. -/
def splitAt (a b c d θ : ℝ) : Prop :=
  selective a b θ ∧ selective c d θ

theorem threshold_interval (a b c d θ : ℝ) :
    splitAt a b c d θ ↔ max b d < θ ∧ θ ≤ min a c := by
  simp only [splitAt, selective, max_lt_iff, le_min_iff]
  tauto

theorem threshold_exists (a b c d : ℝ) :
    (∃ θ, splitAt a b c d θ) ↔ max b d < min a c := by
  constructor
  · rintro ⟨θ, h⟩
    rw [threshold_interval] at h
    exact h.1.trans_le h.2
  · intro h
    exact ⟨min a c, (threshold_interval ..).mpr ⟨h, le_rfl⟩⟩

/-- A response with two silent receivers cannot count as a split. -/
theorem silence_rejected {a b θ : ℝ} (silent : a < θ) :
    ¬ selective a b θ := fun h => silent.not_ge h.1

theorem shared_gain_fails {a b s t θ : ℝ} (positiveS : 0 < s) (positiveT : 0 < t) :
    ¬ splitAt (s * a) (s * b) (t * b) (t * a) θ := by
  rintro ⟨⟨own₁, other₁⟩, ⟨own₂, other₂⟩⟩
  exact FunctionalSpecialization.uniform_impossible positiveS positiveT
    ⟨other₁.trans_le own₁, other₂.trans_le own₂⟩

/-- The two afferents remain part of the same graph. -/
def redistribute (w : ℝ × ℝ) (δ : ℝ) : ℝ × ℝ :=
  (w.1 + δ, w.2 - δ)

theorem same_budget (w : ℝ × ℝ) (δ : ℝ) :
    (redistribute w δ).1 + (redistribute w δ).2 = w.1 + w.2 := by
  simp only [redistribute]
  ring

theorem nonnegative_weights (w : ℝ × ℝ) {δ : ℝ}
    (first : 0 ≤ w.1) (transfer : 0 ≤ δ) (available : δ ≤ w.2) :
    0 ≤ (redistribute w δ).1 ∧ 0 ≤ (redistribute w δ).2 := by
  exact ⟨add_nonneg first transfer, sub_nonneg.mpr available⟩

def drive (w x : ℝ × ℝ) (common : ℝ) : ℝ :=
  common + w.1 * x.1 + w.2 * x.2

theorem drive_change (w x : ℝ × ℝ) (δ common : ℝ) :
    drive (redistribute w δ) x common - drive w x common = δ * (x.1 - x.2) := by
  simp only [redistribute, drive]
  ring

/-- When the coactivity contrast is zero, the budget transfer is invisible
at this receiver. Alignment of learning with an informative input matters. -/
theorem identical_afferents (w : ℝ × ℝ) (x δ common : ℝ) :
    drive (redistribute w δ) (x, x) common = drive w (x, x) common := by
  have h := drive_change w (x, x) δ common
  simp only [sub_self, mul_zero] at h
  exact sub_eq_zero.mp h

theorem mirrored_margin (w x : ℝ × ℝ) (δ common : ℝ) :
    drive (redistribute w δ) x common - drive (redistribute w δ) x.swap common =
      (w.1 - w.2 + 2 * δ) * (x.1 - x.2) := by
  simp only [drive, redistribute, Prod.swap]
  ring

theorem positive_margin (w x : ℝ × ℝ) (δ common : ℝ)
    (preferred : x.2 < x.1) :
    drive (redistribute w δ) x.swap common < drive (redistribute w δ) x common
      ↔ 0 < w.1 - w.2 + 2 * δ := by
  rw [← sub_pos, mirrored_margin]
  exact mul_pos_iff_of_pos_right (sub_pos.mpr preferred)

/-- Existence of a common threshold for mirrored receivers and two
permuted inputs. Local growth of margins need not overcome a change in
common drive between presentations. -/
theorem two_presentations (w x : ℝ × ℝ) (δ common₁ common₂ : ℝ) :
    (∃ θ, splitAt
      (drive (redistribute w δ) x common₁) (drive (redistribute w δ) x.swap common₁)
      (drive (redistribute w δ) x common₂) (drive (redistribute w δ) x.swap common₂) θ) ↔
    |common₁ - common₂| < (w.1 - w.2 + 2 * δ) * (x.1 - x.2) := by
  rw [threshold_exists]
  have margin₁ := mirrored_margin w x δ common₁
  have margin₂ := mirrored_margin w x δ common₂
  have own := show drive (redistribute w δ) x common₁ -
      drive (redistribute w δ) x common₂ = common₁ - common₂ by
    simp only [drive]
    ring
  rw [abs_lt, max_lt_iff, lt_min_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨_, h₁⟩, h₂, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end Research.Perception.EnsembleCompetition
