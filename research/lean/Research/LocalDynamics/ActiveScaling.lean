module

public import Research.LocalDynamics.ActiveDisagreement

@[expose] public section

namespace Research.LocalDynamics.ActiveScaling

open scoped BigOperators

open ActiveDisagreement (consistent gain)

variable {Sensor Hypothesis Outcome : Type*} [DecidableEq Outcome]

/-- Count separated ordered pairs locally, then add the counts across sensors. -/
def totalGain (sensors : Finset Sensor) (candidates : Sensor → Finset Hypothesis)
    (prediction : Sensor → Hypothesis → Outcome) : ℕ :=
  ∑ sensor ∈ sensors, gain (candidates sensor) (prediction sensor)

def survivors (candidates : Sensor → Finset Hypothesis) (prediction : Sensor → Hypothesis → Outcome)
    (observed : Sensor → Outcome) (sensor : Sensor) : Finset Hypothesis :=
  consistent (candidates sensor) (prediction sensor) (observed sensor)

/-- Truthful outcomes preserve each true candidate. Positive total gain
implies some local gain is positive while no set can grow. -/
theorem total_gain_preserves_and_shrinks {sensors : Finset Sensor}
    {candidates : Sensor → Finset Hypothesis} {prediction : Sensor → Hypothesis → Outcome}
    {observed : Sensor → Outcome} {truth : Sensor → Hypothesis}
    (htruth : ∀ sensor ∈ sensors, truth sensor ∈ candidates sensor)
    (hobserved : ∀ sensor ∈ sensors, observed sensor = prediction sensor (truth sensor))
    (positive : 0 < totalGain sensors candidates prediction) :
    (∀ sensor ∈ sensors, truth sensor ∈ survivors candidates prediction observed sensor) ∧
      (∑ sensor ∈ sensors, (survivors candidates prediction observed sensor).card) <
        ∑ sensor ∈ sensors, (candidates sensor).card := by
  constructor
  · intro sensor hm
    rw [survivors, hobserved sensor hm]
    exact ActiveDisagreement.true_candidate_mem (prediction sensor) (htruth sensor hm)
  · obtain ⟨sensor, hm, hs⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp positive
    refine Finset.sum_lt_sum (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)) ⟨sensor, hm, ?_⟩
    rw [survivors, hobserved sensor hm]
    exact (ActiveDisagreement.positive_gain_preserves_and_shrinks hs (htruth sensor hm)).2

/-- A visible drive counts the displayed candidates without weighting by
the size of the candidate set that the observation can split. -/
def visibleDrive (sensors : Finset Sensor) (candidates : Sensor → Finset Hypothesis)
    (visible : Sensor → Hypothesis → Bool) : ℕ :=
  ∑ sensor ∈ sensors, ((candidates sensor).filter fun hypothesis => visible sensor hypothesis).card

/-- Each displayed candidate emits a distinct token. Hidden candidates share
the same null outcome. -/
def visiblePrediction (visible : Sensor → Hypothesis → Bool)
    (sensor : Sensor) (hypothesis : Hypothesis) : Option Hypothesis :=
  if visible sensor hypothesis then some hypothesis else none

def contrastCandidates (sensor : Bool) : Finset ℕ :=
  Finset.range (if sensor then 3 else 7)

def contrastVisible (port sensor : Bool) (hypothesis : ℕ) : Bool :=
  if sensor then port && decide (hypothesis < 2)
  else !port && decide (hypothesis = 0)

theorem contrast_ports_disjoint (sensor : Bool) (hypothesis : ℕ) :
    ¬ (contrastVisible false sensor hypothesis = true ∧
      contrastVisible true sensor hypothesis = true) := by
  cases sensor <;> simp [contrastVisible]

/-- The ports are disjoint at each sensor. The first exposes one of seven
candidates at one site; the second exposes two of three at the other. The
drives are 1 and 2, while the gains are 12 and 6. -/
theorem visible_drive_can_disagree :
    visibleDrive Finset.univ contrastCandidates (contrastVisible false) = 1 ∧
    visibleDrive Finset.univ contrastCandidates (contrastVisible true) = 2 ∧
    totalGain Finset.univ contrastCandidates (visiblePrediction (contrastVisible false)) = 12 ∧
    totalGain Finset.univ contrastCandidates (visiblePrediction (contrastVisible true)) = 6 := by
  decide

def pairDifferent (first second : Outcome) : ℕ :=
  if first ≠ second then 1 else 0

private theorem pairDifferent_eq_if (first second : Outcome) :
    pairDifferent first second = (if first ≠ second then 1 else 0) := rfl

@[simp] theorem pairDifferent_self (value : Outcome) : pairDifferent value value = 0 := by
  simp [pairDifferent]

theorem pairDifferent_comm (first second : Outcome) :
    pairDifferent first second = pairDifferent second first := by
  simp [pairDifferent, ne_comm]

/-- The unordered disagreement count for three model tokens. -/
def unequalTokenPairs (first second third : Outcome) : ℕ :=
  pairDifferent first second + pairDifferent first third + pairDifferent second third

theorem ordered_gain_for_three (prediction : Fin 3 → Outcome) :
    gain Finset.univ prediction =
      2 * unequalTokenPairs (prediction 0) (prediction 1) (prediction 2) := by
  simp only [gain, Finset.card_filter, ← pairDifferent_eq_if, Fin.sum_univ_three,
    pairDifferent_self, zero_add, add_zero]
  unfold unequalTokenPairs
  rw [pairDifferent_comm (prediction 1) (prediction 0),
    pairDifferent_comm (prediction 2) (prediction 0),
    pairDifferent_comm (prediction 2) (prediction 1)]
  ring

theorem token_pairs_all_equal {first second third : Outcome}
    (h₁ : first = second) (h₂ : second = third) :
    unequalTokenPairs first second third = 0 := by
  simp [unequalTokenPairs, h₁, h₂]

theorem token_pairs_two_equal {first second third : Outcome}
    (twoEqual : (first = second ∧ first ≠ third) ∨ (first = third ∧ first ≠ second) ∨
      (second = third ∧ first ≠ second)) :
    unequalTokenPairs first second third = 2 := by
  rcases twoEqual with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp [unequalTokenPairs, pairDifferent, h]
  · simp [unequalTokenPairs, pairDifferent, h, Ne.symm h]
  · simp [unequalTokenPairs, pairDifferent, h]

theorem token_pairs_all_different {first second third : Outcome}
    (h₁ : first ≠ second) (h₂ : first ≠ third) (h₃ : second ≠ third) :
    unequalTokenPairs first second third = 3 := by
  simp [unequalTokenPairs, pairDifferent, h₁, h₂, h₃]

/-- Contribution of one component to the disagreement of three predictions. -/
noncomputable def componentDisagreement (first second third : ℝ) : ℝ :=
  ((first - second)^2 + (first - third)^2 + (second - third)^2) / 2

theorem component_disagreement_variance (first second third : ℝ) :
    let average := (first + second + third) / 3
    componentDisagreement first second third =
      (3 / 2) * ((first - average)^2 + (second - average)^2 + (third - average)^2) := by
  dsimp only [componentDisagreement]
  ring

theorem component_disagreement_nonneg (first second third : ℝ) :
    0 ≤ componentDisagreement first second third := by
  unfold componentDisagreement
  positivity

theorem component_disagreement_zero_iff (first second third : ℝ) :
    componentDisagreement first second third = 0 ↔ first = second ∧ first = third := by
  constructor
  · intro h
    unfold componentDisagreement at h
    have h₁ : (first - second)^2 = 0 := by
      nlinarith only [h, sq_nonneg (first - second), sq_nonneg (first - third),
        sq_nonneg (second - third)]
    have h₂ : (first - third)^2 = 0 := by
      nlinarith only [h, sq_nonneg (first - second), sq_nonneg (first - third),
        sq_nonneg (second - third)]
    exact ⟨sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp h₁),
      sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp h₂)⟩
  · rintro ⟨rfl, rfl⟩
    simp [componentDisagreement]

noncomputable def tokenDisagreement (tokens : Finset Outcome) (first second third : Outcome → ℝ) : ℝ :=
  ∑ token ∈ tokens, componentDisagreement (first token) (second token) (third token)

omit [DecidableEq Outcome] in
/-- Agreement is needed only on the token set being summed. -/
theorem token_disagreement_zero_iff (tokens : Finset Outcome) (first second third : Outcome → ℝ) :
    tokenDisagreement tokens first second third = 0 ↔
      ∀ token ∈ tokens, first token = second token ∧ first token = third token := by
  unfold tokenDisagreement
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => component_disagreement_nonneg _ _ _)]
  exact ⟨fun h token mem => (component_disagreement_zero_iff _ _ _).mp (h token mem),
    fun h token mem => (component_disagreement_zero_iff _ _ _).mpr (h token mem)⟩

def oneHot (selected token : Outcome) : ℝ :=
  if token = selected then 1 else 0

private theorem squared_one_hot_distance (tokens : Finset Outcome) {first second : Outcome}
    (memFirst : first ∈ tokens) (memSecond : second ∈ tokens) :
    (∑ token ∈ tokens, (oneHot first token - oneHot second token)^2) =
      2 * (pairDifferent first second : ℝ) := by
  by_cases same : first = second
  · subst second
    simp
  · have hterm (token : Outcome) :
        (oneHot first token - oneHot second token)^2 = oneHot first token + oneHot second token := by
      by_cases hfirst : token = first
      · norm_num [oneHot, hfirst, same]
      · by_cases hsecond : token = second
        · norm_num [oneHot, hsecond, Ne.symm same]
        · simp [oneHot, hfirst, hsecond]
    rw [Finset.sum_congr rfl (fun token _ => hterm token), Finset.sum_add_distrib]
    norm_num [oneHot, Finset.sum_ite_eq', memFirst, memSecond, pairDifferent, same]

/-- Deterministic token predictions recover the unordered pair count. -/
theorem token_disagreement_one_hot (tokens : Finset Outcome) {first second third : Outcome}
    (memFirst : first ∈ tokens) (memSecond : second ∈ tokens) (memThird : third ∈ tokens) :
    tokenDisagreement tokens (oneHot first) (oneHot second) (oneHot third) =
      (unequalTokenPairs first second third : ℝ) := by
  simp only [tokenDisagreement, componentDisagreement, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [squared_one_hot_distance tokens memFirst memSecond,
    squared_one_hot_distance tokens memFirst memThird, squared_one_hot_distance tokens memSecond memThird]
  simp only [unequalTokenPairs, Nat.cast_add]
  ring

end Research.LocalDynamics.ActiveScaling
