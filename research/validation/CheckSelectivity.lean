import Research.Selectivity

/-! LR-0078. Boundary cases with inclusive spiking and strict rejection. -/
open Research.AESM.GrowthEfficiency Research.Selectivity
open ResponseHistory LocalCompetition ContactExchange WeakInputs Interventions Transfer

-- Three failures of different kinds, one uninterrupted and two
-- recoveries. A replacement by a new identity cannot rescue a lost one.
private def base : Cells := {1,2,3,4}
private def first : Probe := ⟨{1,2,4,9},{1}⟩
private def nextProbe : Probe := ⟨{2,3,9},{4}⟩
private def endProbe : Probe := ⟨{1,2,3,9},∅⟩
private def history := [first,nextProbe,endProbe]
example : firstSet shared base history = {1} := by decide
example : firstSet quiet base history = {3} := by decide
example : firstSet reversed base history = {4} := by decide
example : survivors base history = {2} := by decide
example : recovered base [first,nextProbe] endProbe = {1,3} := by decide
example : survivors base [] = base ∧ recovered base [] endProbe = ∅ := by decide
example : survivors ∅ history = ∅ := by decide
example : firstCount shared base [first,first,first] = 1 := by decide
example : unchanged base first nextProbe = {2} := by decide

-- A common inhibition level may lie exactly at the accepted threshold.
example : ∃ h : ℝ, 0 ≤ h ∧ selective (1.3-h) (1.2-h) 1 ∧ selective (1.4-h) (1.1-h) 1 := by
  rw [retention_and_acquisition]
  norm_num
example : ¬ ∃ h : ℝ, 0 ≤ h ∧ selective (1.3-h) (1.2-h) 1 ∧ selective (1.2-h) (1.1-h) 1 := by
  rw [retention_and_acquisition]
  norm_num
example : ¬ selective 1 1 1 := by norm_num [selective]
example : replacement 0.6 0 = 0.4 ∧ replacement 0.2 0 = 0.2 := by norm_num [replacement,attenuation]
example : replacement 0 0 = 0 := by norm_num [replacement]
example : ∃ w ∈ Set.Icc (0:ℝ) 0.4, 0.55 + 1*w < 1 ∧ 1 ≤ 0.6 + 1*w := by
  rw [recruitment_window (by norm_num) (by norm_num) (by norm_num)]
  norm_num
example : ¬ ∃ w ∈ Set.Icc (0:ℝ) 0.4, 0.6 + 1*w < 1 ∧ 1 ≤ 0.6 + 1*w := by
  rw [recruitment_window (by norm_num) (by norm_num) (by norm_num)]
  norm_num
example : 1 ≤ atThird (0.4*attenuation 0.5) (0.4*attenuation 0.5)
    (0.4*attenuation 0.5) 400 400 :=
  spatial_triplet le_rfl le_rfl le_rfl le_rfl le_rfl
example : ¬ (1 ≤ atThird 0.4 0.4 0 0 0) := by norm_num [atThird]
example : interaction 0.5 0.2 0.6 0.3 = 0 := by norm_num [interaction]
example : diluted 0.4 0 = 0.4 ∧ diluted 0.4 3 = 0.1 := by norm_num [diluted]
example : ¬ selective 1 (0.9 + diluted 0.4 3) 1 ∧ selective 1 (0.9 + diluted 0.4 4) 1 := by
  norm_num [selective,diluted]
