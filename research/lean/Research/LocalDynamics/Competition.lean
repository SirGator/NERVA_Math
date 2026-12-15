import Research.LocalDynamics.Budget

/-! LR-0084. Counterexamples use exact real weights. A target's own
threshold is tested separately from the contact budget of its sources. -/
namespace Research.LocalDynamics.Competition
open Budget Tissue Finset

noncomputable section

variable {E : Type*} [Fintype E] {w r : Tissue.Field E} {b θ : ℝ}

/-- After an overshoot only the residual budget is shared.
The equivalence is written without a possibly tiny divisor. -/
theorem crossing (legal : Legal w r b) (high : b < mass w) (i : E) :
    θ ≤ |shrink b r w i| ↔
    (θ-r i)*(mass w-rowTotal r) ≤ (|w i|-r i)*(b-rowTotal r) := by
  have pos := sub_pos.mpr (legal.fits.trans_lt high)
  rw [proportional legal high,← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ pos]

theorem floor_sufficient (legal : Legal w r b) {i : E} (kept : θ ≤ r i) :
    θ ≤ |shrink b r w i| := kept.trans (protected_floor legal i)

theorem loss_budget (legal : Legal w r b) :
    (∑ i, (|w i|-|shrink b r w i|)) = max 0 (mass w-b) := by
  rw [sum_sub_distrib]
  change mass w - mass (shrink b r w) = _
  rw [exact_mass legal]
  rcases le_total (mass w) b with fits | excess
  · rw [min_eq_left fits,max_eq_left (sub_nonpos.mpr fits),sub_self]
  · rw [min_eq_right excess,max_eq_right (sub_nonneg.mpr excess)]

/-- A new inactive *target* competes for the same source's weight. -/
theorem suppressed :
    ∃ w : Tissue.Field Bool, 1 ≤ w true ∧
      shrink 1 (fun _ => 0) w true = 1/2 ∧
      shrink 1 (fun i => if i then 1 else 0) w true = 1 := by
  refine ⟨fun _ => 1,?_⟩
  norm_num [shrink,project,rowTotal,rest,Fintype.sum_bool]

/-- At the reserve boundary the excess order need not survive. -/
theorem collapsed :
    ∃ w : Tissue.Field Bool, w true < w false ∧
      shrink 0 (fun _ => 0) w true = shrink 0 (fun _ => 0) w false := by
  refine ⟨fun i => if i then 1 else 2,?_⟩
  rw [zero_budget (no_reserve _ le_rfl)]
  norm_num

theorem signed_cancellation :
    ∃ w : Tissue.Field Bool, (∑ i, w i) = 0 ∧ mass w = 2 ∧
      shrink 1 (fun _ => 0) w false = -(1/2) := by
  refine ⟨fun i => if i then 1 else -1,?_⟩
  norm_num [mass,shrink,project,rowTotal,rest,Fintype.sum_bool]

/-- Shrinking the outputs of an inhibitory source can increase net drive
at another cell, even when no individual magnitude has grown. -/
theorem disinhibition :
    ∃ inhib : Tissue.Field Bool, 1.6 + inhib true < 1 ∧
      1 ≤ 1.6 + shrink 1 (fun _ => 0) inhib true := by
  refine ⟨fun _ => -1,?_⟩
  norm_num [shrink,project,rowTotal,rest,Fintype.sum_bool]

/-- A bounded final row does not bound the overshoot before projection. -/
theorem within_window (peak : ℝ) (high : 1 < peak) :
    ∃ w : Tissue.Field Unit, mass w = peak ∧ mass (shrink 1 (fun _ => 0) w) = 1 := by
  refine ⟨fun _ => peak,?_⟩
  have pos : 0 ≤ peak := by linarith
  rw [exact_mass (no_reserve _ zero_le_one)]
  simp [mass,abs_of_nonneg pos,min_eq_right high.le]

end
end Research.LocalDynamics.Competition
