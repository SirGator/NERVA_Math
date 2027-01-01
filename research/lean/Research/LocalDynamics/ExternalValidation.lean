module

public import Mathlib

@[expose] public section

namespace Research.LocalDynamics.ExternalValidation

def indicator : Bool → ℝ
  | false => 0
  | true => 1

/-- Two independently controlled factors, stimulus and action. -/
noncomputable def response (base stimulus action : ℝ) (x a : Bool) : ℝ :=
  base + stimulus * indicator x + action * indicator a

/-- A natural replay in which stimulus and action always change together
cannot detect a gain transfer between them. -/
theorem diagonal_transfer (base stimulus action transfer : ℝ) (x : Bool) :
    response base (stimulus + transfer) (action - transfer) x x =
      response base stimulus action x x := by
  unfold response
  ring

theorem stimulus_matched_difference (base stimulus action : ℝ) (a : Bool) :
    response base stimulus action true a - response base stimulus action false a = stimulus := by
  simp [response, indicator]

theorem action_matched_difference (base stimulus action : ℝ) (x : Bool) :
    response base stimulus action x true - response base stimulus action x false = action := by
  simp [response, indicator]

/-- Crossing the factors identifies the base and both additive gains. -/
theorem crossed_identifies {b s r b' s' r' : ℝ}
    (h : ∀ x a, response b s r x a = response b' s' r' x a) :
    b = b' ∧ s = s' ∧ r = r' := by
  have hb : b = b' := by simpa [response, indicator] using h false false
  have hs : s = s' := by
    rw [← stimulus_matched_difference b s r false, ← stimulus_matched_difference b' s' r' false,
      h true false, h false false]
  have hr : r = r' := by
    rw [← action_matched_difference b s r false, ← action_matched_difference b' s' r' false,
      h false true, h false false]
  exact ⟨hb, hs, hr⟩

/-- In y₁₀ the stimulus is on and the action is off. -/
structure Panel where
  y₀₀ : ℝ
  y₁₀ : ℝ
  y₀₁ : ℝ
  y₁₁ : ℝ

noncomputable def stimulusAt (panel : Panel) (a : Bool) : ℝ :=
  if a then panel.y₁₁ - panel.y₀₁ else panel.y₁₀ - panel.y₀₀

noncomputable def actionAt (panel : Panel) (x : Bool) : ℝ :=
  if x then panel.y₁₁ - panel.y₁₀ else panel.y₀₁ - panel.y₀₀

noncomputable def mixedDifference (panel : Panel) : ℝ :=
  panel.y₁₁ - panel.y₁₀ - panel.y₀₁ + panel.y₀₀

theorem stimulus_contrast_change (panel : Panel) :
    stimulusAt panel true - stimulusAt panel false = mixedDifference panel := by
  simp only [stimulusAt, ite_true, Bool.false_eq_true, ite_false, mixedDifference]
  ring

theorem action_contrast_change (panel : Panel) :
    actionAt panel true - actionAt panel false = mixedDifference panel := by
  simp only [actionAt, ite_true, Bool.false_eq_true, ite_false, mixedDifference]
  ring

theorem common_stimulus_iff (panel : Panel) :
    (∃ contrast : ℝ, ∀ action, stimulusAt panel action = contrast) ↔
      mixedDifference panel = 0 := by
  constructor
  · rintro ⟨contrast, h⟩
    rw [← stimulus_contrast_change, h true, h false, sub_self]
  · intro hm
    refine ⟨stimulusAt panel false, ?_⟩
    intro action
    cases action
    · rfl
    · exact sub_eq_zero.mp ((stimulus_contrast_change panel).trans hm)

/-- Equal weighting gives one summary contrast for the chosen balanced panel. -/
noncomputable def averagedStimulus (panel : Panel) : ℝ :=
  (stimulusAt panel false + stimulusAt panel true) / 2

/-- Each action-conditioned contrast deviates from the balanced average
by half the interaction, with opposite signs in the two conditions. -/
theorem averaged_contrast_deviations (panel : Panel) :
    stimulusAt panel true - averagedStimulus panel = mixedDifference panel / 2 ∧
      averagedStimulus panel - stimulusAt panel false = mixedDifference panel / 2 := by
  rw [← stimulus_contrast_change]
  constructor <;> unfold averagedStimulus <;> ring

/-- The diagonal observations of the mixed and action-only cases agree,
while the independently varied stimulus separates the cases. -/
theorem diagonal_alias_witness :
    (∀ x, response (1 / 4) (1 / 4) (1 / 4) x x = response (1 / 4) 0 (1 / 2) x x) ∧
    (∀ a, response (1 / 4) (1 / 4) (1 / 4) true a -
      response (1 / 4) (1 / 4) (1 / 4) false a = 1 / 4) ∧
    (∀ a, response (1 / 4) 0 (1 / 2) true a -
      response (1 / 4) 0 (1 / 2) false a = 0) := by
  refine ⟨?_, stimulus_matched_difference (1 / 4) (1 / 4) (1 / 4),
    stimulus_matched_difference (1 / 4) 0 (1 / 2)⟩
  intro x
  cases x <;> norm_num [response, indicator]

end Research.LocalDynamics.ExternalValidation
