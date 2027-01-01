module

public import Mathlib

@[expose] public section

namespace Research.LocalDynamics.DelayIdentification

variable {Sample Pattern Class Delay : Type*}

/-- The sample type ranges over the evaluated trials. -/
def HasDecoder (observation : Sample → Pattern) (target : Sample → Class) : Prop :=
  ∃ predict : Pattern → Class, ∀ sample, predict (observation sample) = target sample

def ConflictingPair (observation : Sample → Pattern) (target : Sample → Class) : Prop :=
  ∃ first second : Sample, observation first = observation second ∧ target first ≠ target second

theorem has_decoder_iff_consistent [Nonempty Class]
    (observation : Sample → Pattern) (target : Sample → Class) :
    HasDecoder observation target ↔
      ∀ first second : Sample, observation first = observation second → target first = target second := by
  classical
  constructor
  · rintro ⟨predict, h⟩ first second equalPattern
    exact (h first).symm.trans ((congrArg predict equalPattern).trans (h second))
  · intro consistent
    let predict (pattern : Pattern) : Class :=
      if h : ∃ sample, observation sample = pattern then
        target (Classical.choose h)
      else
        Classical.choice (inferInstance : Nonempty Class)
    refine ⟨predict, ?_⟩
    intro sample
    have observed : ∃ other, observation other = observation sample := ⟨sample, rfl⟩
    simp only [predict, dite_eq_left observed]
    exact consistent _ _ (Classical.choose_spec observed)

theorem conflict_blocks_decoder {observation : Sample → Pattern} {target : Sample → Class}
    (conflict : ConflictingPair observation target) :
    ¬ HasDecoder observation target := by
  rintro ⟨predict, h⟩
  obtain ⟨first, second, equalPattern, unequalTarget⟩ := conflict
  exact unequalTarget ((h first).symm.trans ((congrArg predict equalPattern).trans (h second)))

/-- A deterministic decoder exists exactly when all observed classes agree
within each set of trials with the same pattern. Nonemptiness allows arbitrary
predictions at patterns that do not occur. -/
theorem has_decoder_iff_no_conflict [Nonempty Class]
    (observation : Sample → Pattern) (target : Sample → Class) :
    HasDecoder observation target ↔ ¬ ConflictingPair observation target := by
  classical
  constructor
  · exact fun fitted conflict => conflict_blocks_decoder conflict fitted
  · intro noConflict
    apply (has_decoder_iff_consistent observation target).mpr
    intro first second equalPattern
    by_contra unequalTarget
    exact noConflict ⟨first, second, equalPattern, unequalTarget⟩

theorem decodable_delay_iff {observation : Delay → Sample → Pattern} {target : Sample → Class}
    {correct candidate : Delay} (fitted : HasDecoder (observation correct) target)
    (conflict : ∀ other, other ≠ correct → ConflictingPair (observation other) target) :
    HasDecoder (observation candidate) target ↔ candidate = correct := by
  classical
  constructor
  · intro predicted
    by_contra other
    exact conflict_blocks_decoder (conflict candidate other) predicted
  · rintro rfl
    exact fitted

theorem unique_decodable_delay {observation : Delay → Sample → Pattern} {target : Sample → Class}
    {correct : Delay} (fitted : HasDecoder (observation correct) target)
    (conflict : ∀ other, other ≠ correct → ConflictingPair (observation other) target) :
    ∃! delay, HasDecoder (observation delay) target :=
  ⟨correct, fitted, fun _ fitted' => (decodable_delay_iff fitted conflict).mp fitted'⟩

/-- A score satisfying a strictly positive margin supplies a deterministic
threshold decoder. The conflict test therefore applies to this family too. -/
theorem margin_implies_decoder {observation : Sample → Pattern} {target : Sample → Bool}
    (score : Pattern → ℝ) {threshold margin : ℝ} (hm : 0 < margin)
    (fit : ∀ sample, if target sample then
        threshold + margin ≤ score (observation sample)
      else score (observation sample) ≤ threshold - margin) :
    HasDecoder observation target := by
  refine ⟨fun pattern => decide (threshold ≤ score pattern), ?_⟩
  intro sample
  have h := fit sample
  cases ht : target sample with
  | false =>
      simp only [ht, Bool.false_eq_true, ite_false] at h
      exact decide_eq_false (not_le_of_gt (by linarith only [hm, h]))
  | true =>
      simp only [ht, ite_true] at h
      exact decide_eq_true (by linarith only [hm, h])

def hit [DecidableEq Class] (observation : Sample → Pattern) (target : Sample → Class)
    (predict : Pattern → Class) (sample : Sample) : ℕ :=
  if predict (observation sample) = target sample then 1 else 0

/-- A deterministic predictor can match at most one label of a conflicting pair. -/
theorem conflicting_pair_at_most_one_hit [DecidableEq Class]
    {observation : Sample → Pattern} {target : Sample → Class} (predict : Pattern → Class)
    {first second : Sample} (equalPattern : observation first = observation second)
    (unequalTarget : target first ≠ target second) :
    hit observation target predict first + hit observation target predict second ≤ 1 := by
  unfold hit
  by_cases hFirst : predict (observation first) = target first
  · have hSecond : predict (observation second) ≠ target second := by
      intro hSecond
      exact unequalTarget (hFirst.symm.trans ((congrArg predict equalPattern).trans hSecond))
    simp [hFirst, hSecond]
  · simp only [ite_eq_right hFirst, zero_add]
    split_ifs <;> decide

/-- At most half the observations can be hit when all are counted in
conflicting pairs. Each list entry contributes exactly two observations. -/
theorem conflicting_pairs_at_most_half_hits [DecidableEq Class]
    {observation : Sample → Pattern} {target : Sample → Class} (predict : Pattern → Class)
    (pairs : List (Sample × Sample))
    (conflicts : ∀ pair ∈ pairs, observation pair.1 = observation pair.2 ∧
      target pair.1 ≠ target pair.2) :
    (pairs.map (fun pair => hit observation target predict pair.1 +
      hit observation target predict pair.2)).sum ≤ pairs.length := by
  induction pairs with
  | nil => simp
  | cons pair remaining ih =>
      have h := conflicts pair (by simp)
      have hhead := conflicting_pair_at_most_one_hit predict h.1 h.2
      have htail := ih (fun other hmem => conflicts other (by simp [hmem]))
      simpa [Nat.add_comm] using Nat.add_le_add hhead htail

end Research.LocalDynamics.DelayIdentification
