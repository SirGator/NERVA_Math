import Mathlib

/-!
One integration batch after passive advancement. The gate uses the
voltage before the whole batch. The effective threshold and net input
can differ between the cue and foil batches.
-/
namespace Research.VoltageGatedInput

noncomputable def gate (onset level : ℝ) : ℝ :=
  min 1 (max 0 ((level - onset) / (1 - onset)))

theorem gate_closed {onset level : ℝ} (hOnset : onset < 1) (hLevel : level ≤ onset) :
    gate onset level = 0 := by
  have hRatio := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hLevel) (sub_pos.mpr hOnset).le
  rw [gate, max_eq_left hRatio, min_eq_right zero_le_one]

theorem gate_bounded (onset level : ℝ) : gate onset level ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem gate_monotone {onset : ℝ} (hOnset : onset < 1) : Monotone (gate onset) := by
  intro x y hOrder
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right hOrder _) (sub_pos.mpr hOnset).le))

noncomputable def integrated (baseline excitation strength onset level : ℝ) : ℝ :=
  baseline + excitation * strength * gate onset level

theorem no_positive_input (baseline strength onset level : ℝ) :
    integrated baseline 0 strength onset level = baseline := by
  simp [integrated]

/-- A gain can activate a previously subthreshold cue while leaving the
foil subthreshold precisely when the cue requires less relative gain.
Each coefficient is the positive input magnitude times its voltage gate.
The positive deficits may be measured against different thresholds. -/
theorem selective_gain_iff {cueDeficit foilDeficit cueCoeff foilCoeff : ℝ}
    (hCue : 0 < cueDeficit) (hCueCoeff : 0 < cueCoeff) (hFoilCoeff : 0 ≤ foilCoeff) :
    (∃ strength : ℝ, 0 ≤ strength ∧ cueDeficit ≤ strength * cueCoeff ∧
      strength * foilCoeff < foilDeficit) ↔
      cueDeficit * foilCoeff < foilDeficit * cueCoeff := by
  constructor
  · rintro ⟨strength, _, hActivate, hQuiet⟩
    calc
      cueDeficit * foilCoeff ≤ (strength * cueCoeff) * foilCoeff :=
        mul_le_mul_of_nonneg_right hActivate hFoilCoeff
      _ = (strength * foilCoeff) * cueCoeff := by ring
      _ < foilDeficit * cueCoeff := mul_lt_mul_of_pos_right hQuiet hCueCoeff
  · intro hOrder
    let strength := cueDeficit / cueCoeff
    have hActivate : strength * cueCoeff = cueDeficit := div_mul_cancel₀ _ hCueCoeff.ne'
    have hQuiet : (strength * foilCoeff) * cueCoeff < foilDeficit * cueCoeff := by
      rw [mul_right_comm strength foilCoeff cueCoeff, hActivate]
      exact hOrder
    exact ⟨strength, (div_pos hCue hCueCoeff).le, hActivate.ge,
      lt_of_mul_lt_mul_right hQuiet hCueCoeff.le⟩

end Research.VoltageGatedInput
