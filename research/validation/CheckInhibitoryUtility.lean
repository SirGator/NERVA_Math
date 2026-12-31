import Mathlib.Tactic.Linarith

/-! A diagnostic comparison of intact and blocked projections. The class
is assigned outside the model before either response is observed. -/
namespace Research.InhibitoryUtility

/-- Single simultaneous input batch at exactly the same pre-input state.
v includes the other inputs, w is the magnitude of the inhibitory arrival. -/
def fires (ready : Prop) (v w threshold : ℚ) : Prop :=
  ready ∧ threshold ≤ v - w

theorem veto_iff (ready : Prop) (v w threshold : ℚ) :
    (fires ready v 0 threshold ∧ ¬ fires ready v w threshold) ↔
      ready ∧ 0 ≤ v - threshold ∧ v - threshold < w := by
  unfold fires
  constructor
  · rintro ⟨⟨ok, h⟩, no⟩
    have := lt_of_not_ge (fun ge => no ⟨ok, ge⟩)
    exact ⟨ok, by linarith, by linarith⟩
  · rintro ⟨ok, lo, hi⟩
    exact ⟨⟨ok, by linarith⟩, fun h => by linarith [h.2]⟩

/-- The immediate effect cannot be reversed. Recurrent responses later
in the trial need not obey this implication. -/
theorem one_batch {ready : Prop} {v w threshold : ℚ} (nonneg : 0 ≤ w)
    (spike : fires ready v w threshold) : fires ready v 0 threshold :=
  ⟨spike.1, by linarith [spike.2]⟩

/-- n no-go and n go trials. From blocked to intact, s responses turn
off and r turn on. Of these, b turn off on no-go and g turn on on go.
Unchanged trials fill the remaining slots of their respective class. -/
def fits (n s r b g : ℕ) : Prop :=
  b ≤ s ∧ g ≤ r ∧ b + (r - g) ≤ n ∧ s - b + g ≤ n

/-- Signed improvement in correct responses. -/
def gain (s r b g : ℕ) : ℤ := 2 * ((b : ℤ) + g) - ((s : ℤ) + r)

theorem correct_difference {n s r b g : ℕ} (ok : fits n s r b g) (unchangedCorrect : ℕ) :
    gain s r b g = ((unchangedCorrect + b + g : ℕ) : ℤ) -
      ((unchangedCorrect + (s - b) + (r - g) : ℕ) : ℤ) := by
  unfold fits at ok
  unfold gain
  omega

/-- If only the two transition counts are known, excess transitions
past one class size must contain errors even in the best allocation. -/
def capacity (n s r : ℕ) : ℤ :=
  (s : ℤ) + r - 2 * (((s - n) : ℕ) + ((r - n) : ℕ) : ℤ)

theorem bounds {n s r b g : ℕ} (ok : fits n s r b g) :
    -capacity n s r ≤ gain s r b g ∧ gain s r b g ≤ capacity n s r := by
  unfold fits at ok
  unfold gain capacity
  omega

/-- Both extremes are attainable for the very same switch counts.
No assertion is made about every integer between the two extremes. -/
theorem sharp {n s r : ℕ} (size : s + r ≤ 2 * n) :
    (fits n s r (min s n) (min r n) ∧ gain s r (min s n) (min r n) = capacity n s r) ∧
    (fits n s r (s - n) (r - n) ∧ gain s r (s - n) (r - n) = -capacity n s r) := by
  unfold fits gain capacity
  omega

/-- Except for no changes or every trial switching the same way, the
two counts alone allow both positive and negative utility. -/
theorem both_signs {n s r : ℕ} (size : s + r ≤ 2 * n)
    (changed : 0 < s + r) (notAllOff : s < 2 * n) (notAllOn : r < 2 * n) :
    (∃ b g, fits n s r b g ∧ 0 < gain s r b g) ∧
    (∃ b g, fits n s r b g ∧ gain s r b g < 0) := by
  obtain ⟨⟨hp, ep⟩, ⟨hn, en⟩⟩ := sharp size
  have pos : 0 < capacity n s r := by unfold capacity; omega
  exact ⟨⟨_, _, hp, by omega⟩, ⟨_, _, hn, by omega⟩⟩

/-- Illustrative labels for 200 matched observations with 28 suppressions
and no reverse switch. No task labels were measured in the free run. -/
theorem twenty_eight :
    (fits 100 28 0 0 0 ∧ gain 28 0 0 0 = -28) ∧
    (fits 100 28 0 28 0 ∧ gain 28 0 28 0 = 28) ∧
    ∀ b : ℕ, 0 < gain 28 0 b 0 ↔ 15 ≤ b := by
  unfold fits gain
  exact ⟨by decide, by decide, fun b => by omega⟩

/-- Keeping the same transitions, each formerly helpful flip reclassified
as harmful costs two units. The strict margin protects the sign. -/
theorem robust {s r b g b' g' k : ℕ} (loss : b + g ≤ b' + g' + k)
    (margin : 2 * (k : ℤ) < gain s r b g) : 0 < gain s r b' g' := by
  unfold gain at *
  omega

end Research.InhibitoryUtility
