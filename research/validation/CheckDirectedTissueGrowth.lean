import Mathlib

/-!
The directed replacement policy requires a positive displacement on the
x axis. The other coordinates can vary. This bound applies to paths made
entirely of edges admitted by that policy.
-/
namespace Research.DirectedTissueGrowth

theorem path_displacement {x : ℕ → ℝ} {displacement : ℝ} (n : ℕ)
    (steps : ∀ i < n, displacement ≤ x (i + 1) - x i) :
    x 0 + (n : ℝ) * displacement ≤ x n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hPrefix := ih (fun i hi => steps i (Nat.lt_succ_of_lt hi))
      have hLast := steps n (Nat.lt_succ_self n)
      calc
        x 0 + ((n + 1 : ℕ) : ℝ) * displacement =
            x 0 + (n : ℝ) * displacement + displacement := by
          push_cast
          ring
        _ ≤ x n + displacement := add_le_add hPrefix le_rfl
        _ ≤ x (n + 1) := by linarith

theorem no_closed_directed_path {x : ℕ → ℝ} {displacement : ℝ}
    (hDisplacement : 0 < displacement) {n : ℕ} (hLength : 0 < n)
    (steps : ∀ i < n, displacement ≤ x (i + 1) - x i) :
    x n ≠ x 0 := by
  have hPath := path_displacement n steps
  have hPositive : 0 < (n : ℝ) * displacement :=
    mul_pos (by exact_mod_cast hLength) hDisplacement
  intro hClosed
  rw [hClosed] at hPath
  linarith

/-- Once a present contact has transmitted, a monotonic transmission
record and the replacement guard retain it over any number of steps. -/
theorem transmitting_contact_retained (present transmitted : ℕ → Prop) (start : ℕ)
    (record : ∀ t, transmitted t → transmitted (t + 1))
    (guard : ∀ t, present t → transmitted t → present (t + 1))
    (hPresent : present start) (hTransmitted : transmitted start) (n : ℕ) :
    present (start + n) ∧ transmitted (start + n) := by
  induction n with
  | zero => exact ⟨hPresent, hTransmitted⟩
  | succ n ih =>
      exact ⟨guard (start + n) ih.1 ih.2, record (start + n) ih.2⟩

/-- Local temporal evidence can interpolate within the permitted weight
interval. Coverage and gain are fractions of the available weight range. -/
theorem evidence_weight_bounded {base ceiling coverage gain : ℝ}
    (hWeight : base ≤ ceiling)
    (hCoverage : coverage ∈ Set.Icc (0 : ℝ) 1) (hGain : gain ∈ Set.Icc (0 : ℝ) 1) :
    base + (ceiling - base) * coverage * gain ∈ Set.Icc base ceiling := by
  have room := sub_nonneg.mpr hWeight
  have coverageUse := mul_nonneg room hCoverage.1
  constructor
  · linarith [mul_nonneg coverageUse hGain.1]
  · have gainCap := mul_le_of_le_one_right coverageUse hGain.2
    have coverageCap := mul_le_of_le_one_right room hCoverage.2
    linarith

/-- Linear fading of a frozen weight stays between its endpoint values
and weakens monotonically as the remaining fraction decreases. -/
theorem projection_fade_order {weight retained later earlier : ℝ}
    (hWeight : 0 ≤ weight) (hRetained : retained ∈ Set.Icc (0 : ℝ) 1)
    (hLater : 0 ≤ later) (hOrder : later ≤ earlier) (hEarlier : earlier ≤ 1) :
    weight * retained ≤ weight * (retained + (1 - retained) * later) ∧
    weight * (retained + (1 - retained) * later) ≤
      weight * (retained + (1 - retained) * earlier) ∧
    weight * (retained + (1 - retained) * earlier) ≤ weight := by
  have room := sub_nonneg.mpr hRetained.2
  constructor
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg room hLater)) hWeight
  constructor
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hOrder room)) hWeight
  · have hCap := mul_le_of_le_one_right room hEarlier
    calc
      _ ≤ weight * 1 := mul_le_mul_of_nonneg_left (by linarith) hWeight
      _ = weight := mul_one weight

/-- A local redistribution preserves the pair's total magnitude. Its
donor stays nonnegative and its receiver stays within the learning cap. -/
theorem competition_transfer_bounds {donor receiver cap fraction : ℝ}
    (hDonor : 0 ≤ donor) (hReceiver : receiver ≤ cap)
    (hFraction : fraction ∈ Set.Icc (0 : ℝ) 1) :
    let movement := min (donor * fraction) (cap - receiver)
    donor - movement ∈ Set.Icc (0 : ℝ) donor ∧
      receiver + movement ∈ Set.Icc receiver cap ∧
      (donor - movement) + (receiver + movement) = donor + receiver := by
  dsimp
  have hMove := le_min (mul_nonneg hDonor hFraction.1) (sub_nonneg.mpr hReceiver)
  have hDebit := (min_le_left (donor * fraction) (cap - receiver)).trans
    (mul_le_of_le_one_right hDonor hFraction.2)
  have hCredit := min_le_right (donor * fraction) (cap - receiver)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by ring⟩

/-- The overlap criterion preserves the union of observed matched bins
when using the receiver's bin set alone. -/
theorem competition_preserves_matched_bins {Bin : Type*} [DecidableEq Bin]
    {donor receiver : Finset Bin} (hCovered : donor ⊆ receiver) :
    donor ∪ receiver = receiver := by
  ext i
  simp only [Finset.mem_union]
  exact ⟨fun h => h.elim (fun hi => hCovered hi) id, Or.inr⟩

end Research.DirectedTissueGrowth
