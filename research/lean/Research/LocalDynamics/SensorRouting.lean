module

public import Mathlib

@[expose] public section

/-! E-26 compares two sensor worlds with identical early histories.
A predictor that only sees that history has the same output in both worlds. -/
namespace Research.LocalDynamics.SensorRouting

abbrev Pattern := Bool × Bool

/-- The sensor either preserves the cue order or swaps it. -/
def sensor (swapped : Bool) (cue : Pattern) : Pattern :=
  if swapped then cue.swap else cue

def hit (prediction expected : Pattern) : ℕ :=
  if prediction = expected then 1 else 0

def worldHits (swapped : Bool) (predict : Pattern → Pattern) : ℕ :=
  ∑ cue : Pattern, hit (predict cue) (sensor swapped cue)

def twoWorldHits (predict : Pattern → Pattern) : ℕ :=
  worldHits false predict + worldHits true predict

theorem hit_le_one (prediction expected : Pattern) : hit prediction expected ≤ 1 := by
  by_cases h : prediction = expected <;> simp [hit, h]

/-- At a cue with unequal bits one fixed prediction cannot hit both sensor
worlds, since swapping changes the target pattern. -/
theorem unequal_bits_at_most_one {cue : Pattern} (h : cue.1 ≠ cue.2)
    (prediction : Pattern) :
    hit prediction (sensor false cue) + hit prediction (sensor true cue) ≤ 1 := by
  have different : cue ≠ cue.swap := fun equal => h (congrArg Prod.fst equal)
  by_cases direct : prediction = cue
  · simp [sensor, hit, direct, different]
  · simpa [sensor, hit, direct] using hit_le_one prediction cue.swap

/-- The two equal-bit cues can score twice and the two unequal-bit cues
can score only once, for six of eight exact hits overall. -/
theorem two_world_upper_bound (predict : Pattern → Pattern) :
    twoWorldHits predict ≤ 6 := by
  have total : (∑ cue : Pattern, if cue.1 = cue.2 then 2 else 1) = 6 := by decide
  unfold twoWorldHits worldHits
  rw [← Finset.sum_add_distrib, ← total]
  apply Finset.sum_le_sum
  intro cue _
  by_cases same : cue.1 = cue.2
  · rw [ite_eq_left same]
    exact add_le_add (hit_le_one _ _) (hit_le_one _ _)
  · rw [ite_eq_right same]
    exact unequal_bits_at_most_one same (predict cue)

theorem upper_bound_attained : twoWorldHits id = 6 := by decide

/-- Factoring a prediction through identical observed histories gives the
same bound without any restriction on the history type or decoder. -/
theorem identical_histories_bound {History : Type*} (predict : History → Pattern)
    {direct exchanged : Pattern → History} (same : ∀ cue, direct cue = exchanged cue) :
    worldHits false (predict ∘ direct) + worldHits true (predict ∘ exchanged) ≤ 6 := by
  have equal : exchanged = direct := (funext same).symm
  rw [equal]
  exact two_world_upper_bound (predict ∘ direct)

/-- Requiring equal output bits misses both unequal-bit input patterns in
each individual world. -/
theorem equal_outputs_world_bound (swapped : Bool) (predict : Pattern → Pattern)
    (same : ∀ cue, (predict cue).1 = (predict cue).2) :
    worldHits swapped predict ≤ 2 := by
  have total : (∑ cue : Pattern, if cue.1 = cue.2 then 1 else 0) = 2 := by decide
  unfold worldHits
  rw [← total]
  apply Finset.sum_le_sum
  intro cue _
  by_cases equal : cue.1 = cue.2
  · rw [ite_eq_left equal]
    exact hit_le_one _ _
  · rw [ite_eq_right equal]
    have missed : predict cue ≠ sensor swapped cue := by
      intro h
      have targetEqual : (sensor swapped cue).1 = (sensor swapped cue).2 := by
        simpa [h] using same cue
      apply equal
      cases swapped
      · exact targetEqual
      · exact targetEqual.symm
    simp [hit, missed]

/-- The two extrema use only samples with observed references. Their
attainment requires that both observed classes have representatives. -/
structure ObservedExtrema {Sample : Type*} (potential : Sample → ℝ)
    (event : Sample → Bool) (positiveMin negativeMax : ℝ) : Prop where
  positive_lower : ∀ i, event i = true → positiveMin ≤ potential i
  positive_attained : ∃ i, event i = true ∧ potential i = positiveMin
  negative_upper : ∀ i, event i = false → potential i ≤ negativeMax
  negative_attained : ∃ i, event i = false ∧ potential i = negativeMax

noncomputable def inhibitedPotential (potential gain : ℝ) (inhibitoryCue : Bool) : ℝ :=
  if inhibitoryCue then potential - gain else potential

/-- Once a previously inhibitory cue agrees with the observed positive
class, the contact shifts the positive minimum down by its full gain. -/
theorem aligned_inhibition_extrema {Sample : Type*} {potential : Sample → ℝ}
    {cue event : Sample → Bool} {p₁ n₀ : ℝ}
    (extrema : ObservedExtrema potential event p₁ n₀)
    (aligned : ∀ i, cue i = event i) (gain : ℝ) :
    ObservedExtrema (fun i => inhibitedPotential (potential i) gain (cue i))
      event (p₁ - gain) n₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simpa [inhibitedPotential, (aligned i).trans hi] using
      sub_le_sub_right (extrema.positive_lower i hi) gain
  · obtain ⟨i, hi, he⟩ := extrema.positive_attained
    exact ⟨i, hi, by simp [inhibitedPotential, (aligned i).trans hi, he]⟩
  · intro i hi
    simpa [inhibitedPotential, (aligned i).trans hi] using extrema.negative_upper i hi
  · obtain ⟨i, hi, he⟩ := extrema.negative_attained
    exact ⟨i, hi, by simp [inhibitedPotential, (aligned i).trans hi, he]⟩

/-- Comparing the contact against zero gain recovers exactly the lost gap
between the two observed extrema. -/
theorem aligned_removal_improves_gap (p₁ n₀ : ℝ) {gain : ℝ} (hg : 0 < gain) :
    (p₁ - n₀) - ((p₁ - gain) - n₀) = gain ∧
      (p₁ - gain) - n₀ < p₁ - n₀ := by
  exact ⟨by ring, by linarith⟩

/-- Distinct reference classes sharing the same potential cannot be assigned
correctly by any single threshold on that potential. -/
theorem coincident_potentials_no_threshold {Sample : Type*} (potential : Sample → ℝ)
    (event : Sample → Bool) {positive negative : Sample}
    (hpos : event positive = true) (hneg : event negative = false)
    (coincident : potential positive = potential negative) :
    ¬ ∃ threshold : ℝ,
      (∀ i, event i = true → threshold ≤ potential i) ∧
      (∀ i, event i = false → potential i < threshold) := by
  rintro ⟨threshold, above, below⟩
  have belowNegative := below negative hneg
  rw [← coincident] at belowNegative
  exact (not_lt_of_ge (above positive hpos)) belowNegative

end Research.LocalDynamics.SensorRouting
