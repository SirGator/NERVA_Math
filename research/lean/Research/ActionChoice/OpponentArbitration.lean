module

public import Research.ActionChoice.DirectedReturn

@[expose] public section

/-! A fixed pre-action comparison of two delivered drives. The brake
amplitude is measured at the comparison time. Timing, recovery of a code
and separation of forecaster outputs are assumptions of the scalar model. -/
namespace Research.ActionChoice.OpponentArbitration

open DirectedReturn

def strictWinner (drive rival threshold : ℝ) : Prop :=
  threshold ≤ drive ∧ rival < drive

noncomputable def afterOpponent {Code : Type*} [AddCommGroup Code] [DecidableEq Code]
    (previousChange forecast : Code) (drive brake : ℝ) : ℝ :=
  if forecast = -previousChange then drive - brake else drive

theorem nonmatch_unchanged {Code : Type*} [AddCommGroup Code] [DecidableEq Code]
    {previousChange forecast : Code} (nonmatch : forecast ≠ -previousChange)
    (drive brake : ℝ) : afterOpponent previousChange forecast drive brake = drive := by
  simp [afterOpponent, nonmatch]

/-- Spillover onto the alternate both narrows the effective brake difference
and lowers the alternate's own eligibility. Equal attenuation keeps the order. -/
theorem switch_iff {leader alternate threshold brake spillover : ℝ} :
    strictWinner (alternate - spillover) (leader - brake) threshold ↔
      threshold + spillover ≤ alternate ∧ leader - alternate < brake - spillover := by
  unfold strictWinner
  constructor <;> rintro ⟨eligible, stronger⟩ <;> constructor <;> linarith

/-- With an aligned exact forecast per candidate, only the candidate whose
endpoint code matches the predecessor loses drive in this comparison. -/
theorem aligned_opponent_switch_iff {State Code : Type*} [AddCommGroup Code] [DecidableEq Code]
    (encode : State → Code) (previous current first second : State)
    (firstReturns : encode first = encode previous)
    (secondContinues : encode second ≠ encode previous)
    (leader alternate threshold brake : ℝ) :
    strictWinner
        (afterOpponent (delta encode previous current) (delta encode current second) alternate brake)
        (afterOpponent (delta encode previous current) (delta encode current first) leader brake)
        threshold ↔ threshold ≤ alternate ∧ leader - alternate < brake := by
  have hit : delta encode current first = -delta encode previous current :=
    ((projected_return_iff encode previous current first).mpr firstReturns).symm
  have nonmatch : delta encode current second ≠ -delta encode previous current :=
    fun equal => secondContinues ((projected_return_iff encode previous current second).mp equal.symm)
  rw [nonmatch_unchanged nonmatch]
  simp only [afterOpponent, hit, ite_true, strictWinner]
  constructor <;> rintro ⟨eligible, stronger⟩ <;> exact ⟨eligible, by linarith⟩

/-- A brake cap at or below the old drive gap cannot give the alternate a
strict win, even when it remains eligible. -/
theorem cap_rules_out_switch {leader alternate threshold brake spillover cap : ℝ}
    (bounded : brake ≤ cap) (capBelowGap : cap ≤ leader - alternate)
    (noExcitation : 0 ≤ spillover) :
    ¬ strictWinner (alternate - spillover) (leader - brake) threshold := by
  intro win
  have separation := (switch_iff.mp win).2
  linarith

/-- The threshold is inclusive, while recapturing the ranking is strict. -/
theorem recovery_iff {leader alternate threshold remaining : ℝ} :
    strictWinner (leader - remaining) alternate threshold ↔
      remaining ≤ leader - threshold ∧ remaining < leader - alternate := by
  unfold strictWinner
  constructor <;> rintro ⟨eligible, stronger⟩ <;> constructor <;> linarith

/-- A single positive brake decays geometrically in the absence of further
hits. With positive threshold and ranking slack, the old leader eventually
becomes eligible and strictly stronger at every later comparison. -/
theorem eventually_recovers {leader alternate threshold brake retention : ℝ}
    (initiallyEligible : threshold < leader) (initiallyStronger : alternate < leader)
    (positive : 0 < brake) (retention_nonneg : 0 ≤ retention) (retention_lt_one : retention < 1) :
    ∃ n : ℕ, ∀ k ≥ n, strictWinner (leader - brake * retention ^ k) alternate threshold := by
  let slack := min (leader - threshold) (leader - alternate)
  have slack_pos : 0 < slack := lt_min (sub_pos.mpr initiallyEligible) (sub_pos.mpr initiallyStronger)
  obtain ⟨n, decayed⟩ := exists_pow_lt_of_lt_one (div_pos slack_pos positive) retention_lt_one
  refine ⟨n, fun k later => ?_⟩
  have shrink : retention ^ k ≤ retention ^ n :=
    pow_le_pow_of_le_one retention_nonneg retention_lt_one.le later
  have small : brake * retention ^ k < slack := by
    rw [mul_comm]
    exact (lt_div_iff₀ positive).mp (shrink.trans_lt decayed)
  exact recovery_iff.mpr ⟨(small.trans_le (min_le_left _ _)).le,
    small.trans_le (min_le_right _ _)⟩

/-- If the candidate channels are summed, the two assignments with exactly
one matching forecast deliver the same code. A deterministic router cannot
choose the matching source under both assignments. -/
theorem merged_forecasts_cannot_attribute {Code : Type*} [AddCommGroup Code]
    (previousChange other : Code) (nonmatch : other ≠ -previousChange)
    (route : Code → Bool) :
    (-previousChange, other) ≠ (other, -previousChange) ∧
      ¬ (route (-previousChange + other) = false ∧ route (other + -previousChange) = true) := by
  refine ⟨fun same => nonmatch (congrArg Prod.snd same), ?_⟩
  intro ⟨first, second⟩
  rw [add_comm other (-previousChange), first] at second
  exact Bool.noConfusion second

end Research.ActionChoice.OpponentArbitration
