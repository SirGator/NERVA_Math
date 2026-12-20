/-
# Perturbation bounds for continuous trajectories
-/
import Token.Stability.Continuous

namespace NERVA.Token

noncomputable section

/-- Error carried from the previous state plus the discrepancy of this step. -/
def perturbationEnvelope (gain : ℝ) (err : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => gain * perturbationEnvelope gain err initial n + err n

/-- The transition maps and discrepancy can vary with the token and step. -/
theorem dist_trajectory_le_perturbationEnvelope {S : Type} [MetricSpace S]
    (reference perturbed : ℕ → S → S) (x y : ℕ → S) (gain initial : ℝ) (err : ℕ → ℝ)
    (hg : 0 ≤ gain) (hinit : dist (x 0) (y 0) ≤ initial)
    (hx : ∀ n, x (n + 1) = reference n (x n))
    (hy : ∀ n, y (n + 1) = perturbed n (y n))
    (hgain : ∀ n, dist (reference n (x n)) (reference n (y n)) ≤ gain * dist (x n) (y n))
    (herr : ∀ n, dist (reference n (y n)) (perturbed n (y n)) ≤ err n)
    (n : ℕ) :
    dist (x n) (y n) ≤ perturbationEnvelope gain err initial n := by
  induction n with
  | zero => exact hinit
  | succ n previous =>
      rw [hx, hy, perturbationEnvelope]
      calc
        _ ≤ dist (reference n (x n)) (reference n (y n)) +
            dist (reference n (y n)) (perturbed n (y n)) := dist_triangle _ _ _
        _ ≤ _ := add_le_add ((hgain n).trans (mul_le_mul_of_nonneg_left previous hg)) (herr n)

/-- The perturbed transition's gain permits evaluating every local residual
on the reference trajectory. No perturbed state enters the residual budget. -/
theorem dist_trajectory_le_reference_residual {S : Type} [MetricSpace S]
    (reference perturbed : ℕ → S → S) (x y : ℕ → S) (gain initial : ℝ) (err : ℕ → ℝ)
    (hg : 0 ≤ gain) (hinit : dist (x 0) (y 0) ≤ initial)
    (hx : ∀ n, x (n + 1) = reference n (x n))
    (hy : ∀ n, y (n + 1) = perturbed n (y n))
    (hgain : ∀ n, dist (perturbed n (y n)) (perturbed n (x n)) ≤ gain * dist (y n) (x n))
    (herr : ∀ n, dist (reference n (x n)) (perturbed n (x n)) ≤ err n)
    (n : ℕ) :
    dist (x n) (y n) ≤ perturbationEnvelope gain err initial n := by
  rw [dist_comm]
  exact dist_trajectory_le_perturbationEnvelope perturbed reference y x gain initial err hg
    (by simpa only [dist_comm] using hinit) hy hx hgain
    (fun k => by simpa only [dist_comm] using herr k) n

/-- Closed form with a constant per-step discrepancy and gain different from one. -/
theorem perturbationEnvelope_const (gain err initial : ℝ) (hg : gain ≠ 1) (n : ℕ) :
    perturbationEnvelope gain (fun _ => err) initial n =
      gain ^ n * initial + err * ((1 - gain ^ n) / (1 - gain)) := by
  induction n with
  | zero => simp [perturbationEnvelope]
  | succ n ih =>
      rw [perturbationEnvelope, ih, pow_succ]
      field_simp [sub_ne_zero.mpr (Ne.symm hg)]
      ring

/-- At gain one, the per-step discrepancy accumulates linearly. -/
theorem perturbationEnvelope_unit (err initial : ℝ) (n : ℕ) :
    perturbationEnvelope 1 (fun _ => err) initial n = initial + (n : ℝ) * err := by
  induction n with
  | zero => simp [perturbationEnvelope]
  | succ n ih => rw [perturbationEnvelope, ih]; push_cast; ring

/-- For a contractive step, the geometric error floor is invariant. -/
theorem perturbationEnvelope_le_floor (gain err initial : ℝ)
    (hg : 0 ≤ gain) (hsmall : gain < 1)
    (hinit : initial ≤ err / (1 - gain)) (n : ℕ) :
    perturbationEnvelope gain (fun _ => err) initial n ≤ err / (1 - gain) := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
      rw [perturbationEnvelope]
      calc
        _ ≤ gain * (err / (1 - gain)) + err := add_le_add (mul_le_mul_of_nonneg_left ih hg) le_rfl
        _ = err / (1 - gain) := by
          field_simp [ne_of_gt (sub_pos.mpr hsmall)]
          ring

/-- Reusing the reference activities and gates gives a signed residual.
Summing before taking absolute values retains cancellation within the row. -/
theorem routed_weight_residual_eq {ι : Type} (incoming : Finset ι)
    (weight weight' gate activity : ι → ℝ) :
    (∑ i ∈ incoming, weight i * gate i * activity i) -
      (∑ i ∈ incoming, weight' i * gate i * activity i) =
      ∑ i ∈ incoming, (weight i - weight' i) * gate i * activity i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Changes of signed edge strengths at fixed activity and fixed gates. -/
theorem routed_weight_perturbation_le {ι : Type} (incoming : Finset ι)
    (weight weight' gate activity : ι → ℝ) (bound : ℝ)
    (hgate : ∀ i ∈ incoming, 0 ≤ gate i ∧ gate i ≤ 1)
    (hactivity : ∀ i ∈ incoming, |activity i| ≤ bound) :
    |(∑ i ∈ incoming, weight i * gate i * activity i) -
      (∑ i ∈ incoming, weight' i * gate i * activity i)| ≤
        (∑ i ∈ incoming, |weight i - weight' i|) * bound := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ incoming, |weight i * gate i * activity i - weight' i * gate i * activity i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [show weight i * gate i * activity i - weight' i * gate i * activity i =
        (weight i - weight' i) * (gate i * activity i) by ring]
      rw [abs_mul, abs_mul, abs_of_nonneg (hgate i hi).1]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ 1 * |activity i| := mul_le_mul_of_nonneg_right (hgate i hi).2 (abs_nonneg _)
        _ ≤ bound := by simpa using hactivity i hi

/-- At the same initial state, a Tanh cell with a slow state transfers an
input error through its direct and slow-state paths. -/
theorem tanh_slow_input_perturbation (activity slow input input' memory retention inputGain
    coupling biasNoise err : ℝ) (h : |input - input'| ≤ err) :
    let nextSlow := retention * slow + inputGain * input
    let nextSlow' := retention * slow + inputGain * input'
    |nextSlow - nextSlow'| ≤ |inputGain| * err ∧
      |Real.tanh (memory * activity + input + biasNoise + coupling * nextSlow) -
        Real.tanh (memory * activity + input' + biasNoise + coupling * nextSlow')| ≤
          |1 + coupling * inputGain| * err := by
  dsimp only
  constructor
  · rw [show retention * slow + inputGain * input -
      (retention * slow + inputGain * input') = inputGain * (input - input') by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · apply (abs_tanh_sub_le _ _).trans
    rw [show memory * activity + input + biasNoise + coupling * (retention * slow + inputGain * input) -
      (memory * activity + input' + biasNoise + coupling * (retention * slow + inputGain * input')) =
        (1 + coupling * inputGain) * (input - input') by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- Same-state input perturbations also change the sigmoid update gate.
For bounded candidates and activity, this adds at most
`|inputWeight| / 2` to the input-to-activity gain. -/
theorem gated_input_perturbation
    (activity candidate candidate' input input' gateBase inputWeight gain err : ℝ)
    (hactivity : |activity| ≤ 1) (hcandidate : |candidate'| ≤ 1)
    (hinput : |input - input'| ≤ err) (hc : |candidate - candidate'| ≤ gain * err) :
    let gate := Real.sigmoid (gateBase + inputWeight * input)
    let gate' := Real.sigmoid (gateBase + inputWeight * input')
    |((1 - gate) * activity + gate * candidate) -
      ((1 - gate') * activity + gate' * candidate')| ≤
        (gain + |inputWeight| / 2) * err := by
  dsimp only
  let g := Real.sigmoid (gateBase + inputWeight * input)
  let g' := Real.sigmoid (gateBase + inputWeight * input')
  have hg : 0 ≤ g := Real.sigmoid_nonneg _
  have hg₁ : g ≤ 1 := Real.sigmoid_le_one _
  have hchange : |g - g'| ≤ (|inputWeight| / 4) * err := by
    calc
      _ ≤ (1 / 4 : ℝ) * |gateBase + inputWeight * input -
          (gateBase + inputWeight * input')| := abs_sigmoid_sub_le _ _
      _ = (|inputWeight| / 4) * |input - input'| := by
        rw [show gateBase + inputWeight * input - (gateBase + inputWeight * input') =
          inputWeight * (input - input') by ring, abs_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinput (div_nonneg (abs_nonneg _) (by norm_num))
  have hspan : |candidate' - activity| ≤ 2 := by
    calc
      _ ≤ |candidate'| + |activity| := abs_sub _ _
      _ ≤ 2 := by linarith
  change |((1 - g) * activity + g * candidate) -
    ((1 - g') * activity + g' * candidate')| ≤ _
  rw [show ((1 - g) * activity + g * candidate) - ((1 - g') * activity + g' * candidate') =
    g * (candidate - candidate') + (g - g') * (candidate' - activity) by ring]
  calc
    _ ≤ |g * (candidate - candidate')| + |(g - g') * (candidate' - activity)| :=
      abs_add_le _ _
    _ ≤ gain * err + (|inputWeight| / 4 * err) * 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hg]
      have hfirst : g * |candidate - candidate'| ≤ gain * err := calc
        _ ≤ 1 * |candidate - candidate'| := mul_le_mul_of_nonneg_right hg₁ (abs_nonneg _)
        _ ≤ _ := by simpa using hc
      exact add_le_add hfirst (mul_le_mul hchange hspan (abs_nonneg _)
        ((abs_nonneg (g - g')).trans hchange))
    _ = _ := by ring

/-- The perturbed gate is bounded by both one and the reference gate
plus its error. The gate error multiplies the reference source activity. -/
theorem gated_delivery_coordinate_bound
    (gate gate' activity activity' activityError gateError : ℝ)
    (hg : 0 ≤ gate ∧ gate ≤ 1) (ha : |activity - activity'| ≤ activityError)
    (hd : |gate - gate'| ≤ gateError) :
    |gate * activity - gate' * activity'| ≤
      min 1 (gate' + gateError) * activityError + |activity'| * gateError := by
  have hgate : gate ≤ min 1 (gate' + gateError) :=
    le_min hg.2 (by linarith [(le_abs_self (gate - gate')).trans hd])
  rw [show gate * activity - gate' * activity' =
    gate * (activity - activity') + (gate - gate') * activity' by ring]
  calc
    _ ≤ |gate * (activity - activity')| + |(gate - gate') * activity'| := abs_add_le _ _
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg hg.1]
      have hfirst : gate * |activity - activity'| ≤ min 1 (gate' + gateError) * activityError :=
        mul_le_mul hgate ha (abs_nonneg _) (hg.1.trans hgate)
      rw [mul_comm |activity'| gateError]
      exact add_le_add hfirst (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

/-- If the reference gate is below the sparse threshold, a newly enabled
gate is bounded by the threshold plus the raw gate error. -/
theorem sparse_gate_activation_bound (threshold raw reference error : ℝ)
    (ht : 0 ≤ threshold) (href : reference < threshold) (hraw : raw ≤ 1) (herr : |raw - reference| ≤ error) :
    (if raw < threshold then 0 else raw) ≤ min 1 (threshold + error) := by
  have hupper : raw ≤ threshold + error := by
    linarith [(le_abs_self (raw - reference)).trans herr]
  split
  · exact le_min zero_le_one (add_nonneg ht ((abs_nonneg _).trans herr))
  · exact le_min hraw hupper

/-- A retained reference gate stays retained if the entire raw interval
lies above the threshold. Otherwise the error also covers a drop to zero. -/
theorem sparse_gate_retention_bound (threshold raw reference error : ℝ)
    (href : 0 ≤ reference) (herr : |raw - reference| ≤ error) :
    |(if raw < threshold then 0 else raw) - reference| ≤
      if reference - error < threshold then max error reference else error := by
  by_cases h : raw < threshold
  · have hs : reference - error < threshold := by
      have hl := (neg_le_abs (raw - reference)).trans herr
      linarith
    simp [h, hs, abs_of_nonneg href]
  · by_cases hs : reference - error < threshold
    · simpa [h, hs] using herr.trans (le_max_left error reference)
    · simpa [h, hs] using herr

/-- Strictly separated intervals preserve the order of every selected
and excluded pair, regardless of ties within the two groups. -/
theorem budgeted_gate_order {ι : Type} (selected excluded : Set ι)
    (gate : ι → ℝ) (selectedLower excludedUpper : ℝ)
    (hselected : ∀ i ∈ selected, selectedLower ≤ gate i)
    (hexcluded : ∀ j ∈ excluded, gate j ≤ excludedUpper)
    (hseparation : excludedUpper < selectedLower) :
    ∀ i ∈ selected, ∀ j ∈ excluded, gate j < gate i := by
  intro i hi j hj
  exact ((hexcluded j hj).trans_lt hseparation).trans_le (hselected i hi)

/-- The order on positive gates used to allocate an incoming slot. -/
private def gateAhead (value : ℝ) (edge : ℕ) (candidate : ℝ) (id : ℕ) : Prop :=
  0 < value ∧ (candidate < value ∨ (candidate = value ∧ edge < id))

private theorem gateAhead_mono {a b x y : ℝ} {edge id : ℕ}
    (hab : a ≤ b) (hyx : y ≤ x) (h : gateAhead a edge x id) :
    gateAhead b edge y id := by
  refine ⟨h.1.trans_le hab, ?_⟩
  rcases h.2 with h | ⟨heq, hid⟩
  · exact Or.inl (hyx.trans_lt (h.trans_le hab))
  · have hyb : y ≤ b := hyx.trans (heq.le.trans hab)
    rcases hyb.lt_or_eq with hlt | he
    · exact Or.inl hlt
    · exact Or.inr ⟨he, hid⟩

/-- Counting lower endpoints against the candidate's upper endpoint
underestimates its competitors. Counting upper endpoints against its
lower endpoint overestimates them, including identity ties. -/
theorem budgeted_gate_rank_bounds (others : Finset ℕ) (id : ℕ)
    (lo hi value : ℕ → ℝ)
    (hl : ∀ i, lo i ≤ value i) (hh : ∀ i, value i ≤ hi i) :
    letI := Classical.propDecidable
    (others.filter (fun i => gateAhead (lo i) i (hi id) id)).card ≤
      (others.filter (fun i => gateAhead (value i) i (value id) id)).card ∧
    (others.filter (fun i => gateAhead (value i) i (value id) id)).card ≤
      (others.filter (fun i => gateAhead (hi i) i (lo id) id)).card := by
  classical
  constructor <;> apply Finset.card_le_card <;> intro i hiMem
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiMem).1,
      gateAhead_mono (hl i) (hh id) (Finset.mem_filter.mp hiMem).2⟩
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiMem).1,
      gateAhead_mono (hh i) (hl id) (Finset.mem_filter.mp hiMem).2⟩

/-- The sum of the largest nonnegative envelopes dominates any feasible
subset with at most as many available slots. -/
theorem budgeted_optional_sum_le {ι : Type} [DecidableEq ι]
    (active largest : Finset ι) (bound : ι → ℝ) (cutoff : ℝ)
    (hcut : 0 ≤ cutoff) (hcard : active.card ≤ largest.card)
    (hlo : ∀ i ∈ largest \ active, cutoff ≤ bound i)
    (hhi : ∀ i ∈ active \ largest, bound i ≤ cutoff) :
    ∑ i ∈ active, bound i ≤ ∑ i ∈ largest, bound i := by
  have hc : ((active \ largest).card : ℝ) ≤ ((largest \ active).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_le_card_sdiff_iff.mpr hcard
  have hleft := Finset.sum_sdiff (f := bound)
    (Finset.inter_subset_left : active ∩ largest ⊆ active)
  have hright := Finset.sum_sdiff (f := bound)
    (Finset.inter_subset_right : active ∩ largest ⊆ largest)
  rw [Finset.inter_comm active largest, Finset.sdiff_inter_self_right,
    Finset.inter_comm largest active] at hleft
  rw [Finset.sdiff_inter_self_right] at hright
  have hs : ∑ i ∈ active \ largest, bound i ≤ ∑ i ∈ largest \ active, bound i := calc
    _ ≤ ∑ _i ∈ active \ largest, cutoff := Finset.sum_le_sum hhi
    _ ≤ ∑ _i ∈ largest \ active, cutoff := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc hcut
    _ ≤ _ := Finset.sum_le_sum hlo
  linarith

/-- Equal occupancy allows the extremal prefix to include signed values.
Subtracting the rank cutoff turns this into a nonnegative-cutoff comparison. -/
theorem budgeted_optional_sum_le_of_card_eq {ι : Type} [DecidableEq ι]
    (active largest : Finset ι) (bound : ι → ℝ) (cutoff : ℝ)
    (hcard : active.card = largest.card)
    (hlo : ∀ i ∈ largest \ active, cutoff ≤ bound i)
    (hhi : ∀ i ∈ active \ largest, bound i ≤ cutoff) :
    ∑ i ∈ active, bound i ≤ ∑ i ∈ largest, bound i := by
  have h := budgeted_optional_sum_le active largest (fun i => bound i - cutoff)
    0 (le_refl _) hcard.le
    (fun i hi => sub_nonneg.mpr (hlo i hi))
    (fun i hi => sub_nonpos.mpr (hhi i hi))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at h
  linarith

/-- The selected coordinate contributes to its own mean. The coefficient of
its error after centering is therefore `1 - 1/n`. -/
theorem centered_coordinate_error_bound {ι : Type} [DecidableEq ι]
    (rows : Finset ι) (value value' error : ι → ℝ) (i : ι) (hi : i ∈ rows)
    (herr : ∀ j ∈ rows, |value j - value' j| ≤ error j) :
    |(value i - (∑ j ∈ rows, value j) / (rows.card : ℝ)) -
      (value' i - (∑ j ∈ rows, value' j) / (rows.card : ℝ))| ≤
        (1 - 1 / (rows.card : ℝ)) * error i +
          (∑ j ∈ rows.erase i, error j) / (rows.card : ℝ) := by
  let n : ℝ := rows.card
  have hn : 1 ≤ n := by
    change (1 : ℝ) ≤ (rows.card : ℝ)
    exact_mod_cast Finset.one_le_card.mpr ⟨i, hi⟩
  have hnpos : 0 < n := by linarith
  have hc : 0 ≤ 1 - 1 / n := sub_nonneg.mpr (by
    apply (div_le_iff₀ hnpos).mpr
    simpa using hn)
  have he : |∑ j ∈ rows.erase i, (value j - value' j)| ≤ ∑ j ∈ rows.erase i, error j :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      (fun j hj => herr j (Finset.mem_of_mem_erase hj)))
  change |(value i - (∑ j ∈ rows, value j) / n) -
    (value' i - (∑ j ∈ rows, value' j) / n)| ≤ _
  rw [show (value i - (∑ j ∈ rows, value j) / n) -
    (value' i - (∑ j ∈ rows, value' j) / n) =
    (1 - 1 / n) * (value i - value' i) - (∑ j ∈ rows.erase i, (value j - value' j)) / n by
      rw [Finset.sum_sub_distrib,
        ← Finset.sum_erase_add rows value hi, ← Finset.sum_erase_add rows value' hi]
      ring]
  calc
    _ ≤ |(1 - 1 / n) * (value i - value' i)| +
        |(∑ j ∈ rows.erase i, (value j - value' j)) / n| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hc, abs_div, abs_of_pos hnpos]
      exact add_le_add (mul_le_mul_of_nonneg_left (herr i hi) hc)
        (div_le_div_of_nonneg_right he hnpos.le)

/-- Moving mean subtraction onto the weights preserves correlations among
the centered feature errors. -/
theorem centered_projection_error_bound {ι : Type}
    (rows : Finset ι) (weight delta error : ι → ℝ)
    (herr : ∀ j ∈ rows, |delta j| ≤ error j) :
    |∑ j ∈ rows, weight j * (delta j - (∑ k ∈ rows, delta k) / (rows.card : ℝ))| ≤
      ∑ j ∈ rows, |weight j - (∑ k ∈ rows, weight k) / (rows.card : ℝ)| * error j := by
  let n : ℝ := rows.card
  have heq : (∑ j ∈ rows, weight j * (delta j - (∑ k ∈ rows, delta k) / n)) =
      ∑ j ∈ rows, (weight j - (∑ k ∈ rows, weight k) / n) * delta j := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  change |(∑ j ∈ rows, weight j * (delta j - (∑ k ∈ rows, delta k) / n))| ≤ _
  rw [heq]
  calc
    _ ≤ ∑ j ∈ rows, |(weight j - (∑ k ∈ rows, weight k) / n) * delta j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (herr j hj) (abs_nonneg _)

end

end NERVA.Token
