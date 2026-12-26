/-
# Bounds for a causal attention readout

Each query supplies its visible keys as a finite set. The bounds apply
coordinatewise, including to a sliding window and to a score bias.
-/
import Token.Stability.Contraction

namespace NERVA.Token

noncomputable section

/-- Softmax over the visible keys of one query. -/
def maskedSoftmax {ι : Type} (visible : Finset ι) (score : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (score i) / ∑ j ∈ visible, Real.exp (score j)

theorem maskedSoftmax_nonneg {ι : Type} (visible : Finset ι) (score : ι → ℝ) (i : ι) :
    0 ≤ maskedSoftmax visible score i := by
  exact div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun j _ => Real.exp_nonneg (score j))

theorem sum_maskedSoftmax {ι : Type} (visible : Finset ι) (score : ι → ℝ)
    (hne : visible.Nonempty) : ∑ i ∈ visible, maskedSoftmax visible score i = 1 := by
  have hpos : 0 < ∑ j ∈ visible, Real.exp (score j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos (score j)) hne
  simp only [maskedSoftmax, ← Finset.sum_div]
  exact div_self (ne_of_gt hpos)

/-- Subtracting a row constant (such as the maximum score) leaves
the masked softmax unchanged. -/
theorem maskedSoftmax_shift {ι : Type} (visible : Finset ι) (score : ι → ℝ)
    (shift : ℝ) (i : ι) :
    maskedSoftmax visible (fun j => score j + shift) i = maskedSoftmax visible score i := by
  simp only [maskedSoftmax, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos shift).ne'

/-- Bounded score perturbations change the normalized probability by
at most a multiplicative factor of `exp (2 * error)`. -/
theorem maskedSoftmax_relative_bound {ι : Type} (visible : Finset ι)
    (score score' : ι → ℝ) (error : ℝ) (i : ι)
    (hi : i ∈ visible) (herror : ∀ j ∈ visible, |score j - score' j| ≤ error) :
    maskedSoftmax visible score i ≤ Real.exp (2 * error) * maskedSoftmax visible score' i := by
  let sum := ∑ j ∈ visible, Real.exp (score j)
  let sum' := ∑ j ∈ visible, Real.exp (score' j)
  have hsum : 0 < sum :=
    Finset.sum_pos (fun j _ => Real.exp_pos (score j)) ⟨i, hi⟩
  have hsum' : 0 < sum' :=
    Finset.sum_pos (fun j _ => Real.exp_pos (score' j)) ⟨i, hi⟩
  have hnum : Real.exp (score i) ≤ Real.exp error * Real.exp (score' i) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (herror i hi)).2])
  have hden : sum' ≤ Real.exp error * sum := by
    dsimp [sum', sum]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (herror j hj)).1])
  change Real.exp (score i) / sum ≤ Real.exp (2 * error) * (Real.exp (score' i) / sum')
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hsum hsum').mpr
  calc
    Real.exp (score i) * sum'
        ≤ (Real.exp error * Real.exp (score' i)) * (Real.exp error * sum) :=
      mul_le_mul hnum hden hsum'.le (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = Real.exp (2 * error) * Real.exp (score' i) * sum := by
      rw [two_mul, Real.exp_add]
      ring

/-- The L¹ difference of the two attention rows under bounded score error. -/
theorem sum_abs_maskedSoftmax_sub_le {ι : Type} (visible : Finset ι)
    (score score' : ι → ℝ) (error : ℝ) (hne : visible.Nonempty) (he : 0 ≤ error)
    (herror : ∀ j ∈ visible, |score j - score' j| ≤ error) :
    (∑ i ∈ visible, |maskedSoftmax visible score i - maskedSoftmax visible score' i|) ≤
      Real.exp (2 * error) - 1 := by
  let factor := Real.exp (2 * error)
  have hf : 0 ≤ factor - 1 := by
    have := Real.exp_monotone (show (0 : ℝ) ≤ 2 * error by linarith)
    simpa [factor, sub_nonneg] using this
  calc
    _ ≤ ∑ i ∈ visible, (factor - 1) * maskedSoftmax visible score' i := by
      apply Finset.sum_le_sum
      intro i hi
      have forward := maskedSoftmax_relative_bound visible score score' error i hi herror
      have reverse := maskedSoftmax_relative_bound visible score' score error i hi
        (fun j hj => by rw [abs_sub_comm]; exact herror j hj)
      let a := maskedSoftmax visible score i
      let b := maskedSoftmax visible score' i
      change a ≤ factor * b at forward
      change b ≤ factor * a at reverse
      change |a - b| ≤ (factor - 1) * b
      by_cases h : b ≤ a
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith
      · have hab : a ≤ b := le_of_not_ge h
        rw [abs_of_nonpos (sub_nonpos.mpr hab)]
        calc
          _ ≤ (factor - 1) * a := by linarith
          _ ≤ (factor - 1) * b := mul_le_mul_of_nonneg_left hab hf
    _ = _ := by rw [← Finset.mul_sum, sum_maskedSoftmax visible score' hne, mul_one]

/-- Range preservation for one coordinate of a weighted attention output. -/
theorem weighted_readout_mem_interval {ι : Type} (visible : Finset ι)
    (probability value : ι → ℝ) (lower upper : ℝ)
    (hnonneg : ∀ i ∈ visible, 0 ≤ probability i)
    (hsum : ∑ i ∈ visible, probability i = 1)
    (hvalue : ∀ i ∈ visible, lower ≤ value i ∧ value i ≤ upper) :
    lower ≤ (∑ i ∈ visible, probability i * value i) ∧
      (∑ i ∈ visible, probability i * value i) ≤ upper := by
  constructor
  · have h := Finset.sum_le_sum (s := visible) (fun i hi =>
      mul_le_mul_of_nonneg_left (hvalue i hi).1 (hnonneg i hi))
    rwa [← Finset.sum_mul, hsum, one_mul] at h
  · have h := Finset.sum_le_sum (s := visible) (fun i hi =>
      mul_le_mul_of_nonneg_left (hvalue i hi).2 (hnonneg i hi))
    rwa [← Finset.sum_mul, hsum, one_mul] at h

/-- The softmax context and its interpolated residual stay in the same interval
when the current readout and every visible value are in that interval. -/
theorem mixed_attention_mem_interval {ι : Type} (visible : Finset ι)
    (score value : ι → ℝ) (mix current lower upper : ℝ)
    (hne : visible.Nonempty) (hmix : 0 ≤ mix ∧ mix ≤ 1)
    (hcurrent : lower ≤ current ∧ current ≤ upper)
    (hvalue : ∀ i ∈ visible, lower ≤ value i ∧ value i ≤ upper) :
    let result := (1 - mix) * current +
      mix * (∑ i ∈ visible, maskedSoftmax visible score i * value i)
    lower ≤ result ∧ result ≤ upper := by
  dsimp only
  have hc := weighted_readout_mem_interval visible (maskedSoftmax visible score) value lower upper
    (fun i _ => maskedSoftmax_nonneg visible score i) (sum_maskedSoftmax visible score hne) hvalue
  have hrest := sub_nonneg.mpr hmix.2
  constructor
  · have h := add_le_add (mul_le_mul_of_nonneg_left hcurrent.1 hrest)
      (mul_le_mul_of_nonneg_left hc.1 hmix.1)
    linarith
  · have h := add_le_add (mul_le_mul_of_nonneg_left hcurrent.2 hrest)
      (mul_le_mul_of_nonneg_left hc.2 hmix.1)
    linarith

/-- The change of one attention coordinate separates value error from the
L¹ change of the attention weights, on the same visible set. -/
theorem weighted_readout_sub_le {ι : Type} (visible : Finset ι)
    (probability probability' value value' : ι → ℝ) (valueError bound : ℝ)
    (hnonneg : ∀ i ∈ visible, 0 ≤ probability i)
    (hsum : ∑ i ∈ visible, probability i = 1)
    (herror : ∀ i ∈ visible, |value i - value' i| ≤ valueError)
    (hvalue : ∀ i ∈ visible, |value' i| ≤ bound) :
    |(∑ i ∈ visible, probability i * value i) -
      (∑ i ∈ visible, probability' i * value' i)| ≤
        valueError + bound * ∑ i ∈ visible, |probability i - probability' i| := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ visible, |probability i * value i - probability' i * value' i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ visible, (probability i * valueError + |probability i - probability' i| * bound) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [show probability i * value i - probability' i * value' i =
        probability i * (value i - value' i) + (probability i - probability' i) * value' i by ring]
      calc
        _ ≤ |probability i * (value i - value' i)| +
            |(probability i - probability' i) * value' i| := abs_add_le _ _
        _ ≤ _ := by
          simp only [abs_mul, abs_of_nonneg (hnonneg i hi)]
          exact add_le_add (mul_le_mul_of_nonneg_left (herror i hi) (hnonneg i hi))
            (mul_le_mul_of_nonneg_left (hvalue i hi) (abs_nonneg _))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum, one_mul, mul_comm bound]

/-- End-to-end coordinate bound for an attention residual when scores, values,
and the direct readout are perturbed on a fixed visible window. -/
theorem mixed_attention_sub_le {ι : Type} (visible : Finset ι)
    (score score' value value' : ι → ℝ) (mix current current' scoreError valueError bound : ℝ)
    (hne : visible.Nonempty) (hmix : 0 ≤ mix ∧ mix ≤ 1) (he : 0 ≤ scoreError)
    (hb : 0 ≤ bound) (hscore : ∀ i ∈ visible, |score i - score' i| ≤ scoreError)
    (herror : ∀ i ∈ visible, |value i - value' i| ≤ valueError)
    (hvalue : ∀ i ∈ visible, |value' i| ≤ bound) :
    let context := Finset.sum visible (fun i => maskedSoftmax visible score i * value i)
    let context' := Finset.sum visible (fun i => maskedSoftmax visible score' i * value' i)
    |((1 - mix) * current + mix * context) -
      ((1 - mix) * current' + mix * context')| ≤
        (1 - mix) * |current - current'| +
          mix * (valueError + bound * (Real.exp (2 * scoreError) - 1)) := by
  dsimp only
  let a := Finset.sum visible (fun i => maskedSoftmax visible score i * value i)
  let b := Finset.sum visible (fun i => maskedSoftmax visible score' i * value' i)
  have hcontext := weighted_readout_sub_le visible
    (maskedSoftmax visible score) (maskedSoftmax visible score') value value' valueError bound
    (fun i _ => maskedSoftmax_nonneg visible score i)
    (sum_maskedSoftmax visible score hne) herror hvalue
  have hprob := sum_abs_maskedSoftmax_sub_le visible score score' scoreError hne he hscore
  have hbound : |a - b| ≤ valueError + bound * (Real.exp (2 * scoreError) - 1) :=
    hcontext.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprob hb))
  change |((1 - mix) * current + mix * a) - ((1 - mix) * current' + mix * b)| ≤ _
  rw [show ((1 - mix) * current + mix * a) - ((1 - mix) * current' + mix * b) =
    (1 - mix) * (current - current') + mix * (a - b) by ring]
  calc
    _ ≤ |(1 - mix) * (current - current')| + |mix * (a - b)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hmix.2), abs_of_nonneg hmix.1]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound hmix.1)

/-- Real-arithmetic linear projection of a readout coordinate vector. -/
def linearProjection {ι : Type} (coordinates : Finset ι) (weights features : ι → ℝ) : ℝ :=
  ∑ i ∈ coordinates, weights i * features i

/-- A projection error has two terms: the input perturbation weighted by
the original weights, and the weight perturbation weighted by the new inputs. -/
theorem linearProjection_sub_le {ι : Type} (coordinates : Finset ι)
    (weights weights' features features' : ι → ℝ) (featureError weightError : ℝ)
    (hf : ∀ i ∈ coordinates, |features i - features' i| ≤ featureError)
    (hw : ∀ i ∈ coordinates, |weights i - weights' i| ≤ weightError) :
    |linearProjection coordinates weights features - linearProjection coordinates weights' features'| ≤
      (∑ i ∈ coordinates, |weights i|) * featureError +
        weightError * ∑ i ∈ coordinates, |features' i| := by
  simp only [linearProjection, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ coordinates, |weights i * features i - weights' i * features' i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ coordinates, (|weights i| * featureError + weightError * |features' i|) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [show weights i * features i - weights' i * features' i =
        weights i * (features i - features' i) + (weights i - weights' i) * features' i by ring]
      calc
        _ ≤ |weights i * (features i - features' i)| +
            |(weights i - weights' i) * features' i| := abs_add_le _ _
        _ ≤ _ := by
          simp only [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hw i hi) (abs_nonneg _))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Attention scores use a scaled query-key dot product and an additive bias.
The coefficient can be instantiated with the reciprocal square-root of
the query width. -/
theorem biased_dot_score_sub_le {ι : Type} (coordinates : Finset ι)
    (query query' key key' : ι → ℝ) (scale bias bias' queryError keyError : ℝ)
    (hs : 0 ≤ scale)
    (hq : ∀ i ∈ coordinates, |query i - query' i| ≤ queryError)
    (hk : ∀ i ∈ coordinates, |key i - key' i| ≤ keyError) :
    |(scale * linearProjection coordinates query key + bias) -
      (scale * linearProjection coordinates query' key' + bias')| ≤
        scale * ((∑ i ∈ coordinates, |query i|) * keyError +
          queryError * ∑ i ∈ coordinates, |key' i|) + |bias - bias'| := by
  let a := linearProjection coordinates query key
  let b := linearProjection coordinates query' key'
  have h := linearProjection_sub_le coordinates query query' key key' keyError queryError hk hq
  change |(scale * a + bias) - (scale * b + bias')| ≤ _
  rw [show (scale * a + bias) - (scale * b + bias') =
    scale * (a - b) + (bias - bias') by ring]
  calc
    _ ≤ |scale * (a - b)| + |bias - bias'| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hs]
      exact add_le_add (mul_le_mul_of_nonneg_left h hs) le_rfl

/-- The feature vector obtained by mixing the current readout with the
softmax-weighted values of the visible keys. -/
def mixedReadout {ι κ : Type} (visible : Finset ι) (score : ι → ℝ)
    (value : ι → κ → ℝ) (mix : ℝ) (current : κ → ℝ) (j : κ) : ℝ :=
  (1 - mix) * current j + mix * ∑ i ∈ visible, maskedSoftmax visible score i * value i j

/-- A logit error budget for a fixed causal window, allowing perturbations of
scores, values, the residual readout, and the head's weights and bias. -/
theorem attention_logit_sub_le {ι κ : Type}
    (visible : Finset ι) (coordinates : Finset κ)
    (score score' : ι → ℝ) (value value' : ι → κ → ℝ)
    (current current' weights weights' : κ → ℝ)
    (mix bias bias' scoreError valueError currentError weightError valueBound : ℝ)
    (hne : visible.Nonempty) (hmix : 0 ≤ mix ∧ mix ≤ 1) (he : 0 ≤ scoreError)
    (hb : 0 ≤ valueBound) (hw₀ : 0 ≤ weightError)
    (hs : ∀ i ∈ visible, |score i - score' i| ≤ scoreError)
    (hv : ∀ i ∈ visible, ∀ j ∈ coordinates, |value i j - value' i j| ≤ valueError)
    (hc : ∀ j ∈ coordinates, |current j - current' j| ≤ currentError)
    (hw : ∀ j ∈ coordinates, |weights j - weights' j| ≤ weightError)
    (hvb : ∀ i ∈ visible, ∀ j ∈ coordinates, |value' i j| ≤ valueBound)
    (hcb : ∀ j ∈ coordinates, |current' j| ≤ valueBound) :
    let featureError := (1 - mix) * currentError +
      mix * (valueError + valueBound * (Real.exp (2 * scoreError) - 1))
    let readout := mixedReadout visible score value mix current
    let readout' := mixedReadout visible score' value' mix current'
    |(linearProjection coordinates weights readout + bias) -
      (linearProjection coordinates weights' readout' + bias')| ≤
        (∑ j ∈ coordinates, |weights j|) * featureError +
          weightError * ((coordinates.card : ℝ) * valueBound) + |bias - bias'| := by
  dsimp only
  let featureError := (1 - mix) * currentError +
    mix * (valueError + valueBound * (Real.exp (2 * scoreError) - 1))
  let readout := mixedReadout visible score value mix current
  let readout' := mixedReadout visible score' value' mix current'
  have hf (j : κ) (hj : j ∈ coordinates) : |readout j - readout' j| ≤ featureError := by
    have h := mixed_attention_sub_le visible score score' (fun i => value i j)
      (fun i => value' i j) mix (current j) (current' j) scoreError valueError valueBound
      hne hmix he hb hs (fun i hi => hv i hi j hj) (fun i hi => hvb i hi j hj)
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (hc j hj) (sub_nonneg.mpr hmix.2)) le_rfl)
  have hsum : (∑ j ∈ coordinates, |readout' j|) ≤ (coordinates.card : ℝ) * valueBound := by
    calc
      _ ≤ ∑ j ∈ coordinates, valueBound := by
        apply Finset.sum_le_sum
        intro j hj
        exact abs_le.mpr (mixed_attention_mem_interval visible score' (fun i => value' i j)
          mix (current' j) (-valueBound) valueBound hne hmix
          (abs_le.mp (hcb j hj)) (fun i hi => abs_le.mp (hvb i hi j hj)))
      _ = _ := by simp
  have h := biased_dot_score_sub_le coordinates weights weights' readout readout'
    1 bias bias' weightError featureError zero_le_one hw hf
  simp only [one_mul] at h
  exact h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hw₀)) le_rfl)

/-- Independent error budgets for the winning logit and each competitor
preserve a strict winner when their sum fits inside the original margin. -/
theorem strict_argmax_preserved {ι : Type} (candidates : Finset ι)
    (logit logit' error : ι → ℝ) (winner : ι) (hwinner : winner ∈ candidates)
    (herror : ∀ i ∈ candidates, |logit i - logit' i| ≤ error i)
    (hmargin : ∀ i ∈ candidates, i ≠ winner →
      error winner + error i < logit winner - logit i) :
    ∀ i ∈ candidates, i ≠ winner → logit' i < logit' winner := by
  intro i hi hne
  linarith [(abs_le.mp (herror winner hwinner)).2,
    (abs_le.mp (herror i hi)).1, hmargin i hi hne]

/-- Bound the error of the difference of two logits from a fixed head.
Shared weights cancel before bounding the coordinate errors. -/
theorem linear_logit_margin_sub_le {κ : Type} (coordinates : Finset κ)
    (winnerWeight otherWeight features features' error : κ → ℝ)
    (winnerBias otherBias : ℝ)
    (herr : ∀ j ∈ coordinates, |features j - features' j| ≤ error j) :
    let margin := (linearProjection coordinates winnerWeight features + winnerBias) -
      (linearProjection coordinates otherWeight features + otherBias)
    let margin' := (linearProjection coordinates winnerWeight features' + winnerBias) -
      (linearProjection coordinates otherWeight features' + otherBias)
    |margin - margin'| ≤ ∑ j ∈ coordinates, |winnerWeight j - otherWeight j| * error j := by
  dsimp only
  simp only [linearProjection]
  have hsplit :
      (((∑ j ∈ coordinates, winnerWeight j * features j) + winnerBias) -
       ((∑ j ∈ coordinates, otherWeight j * features j) + otherBias)) -
      (((∑ j ∈ coordinates, winnerWeight j * features' j) + winnerBias) -
       ((∑ j ∈ coordinates, otherWeight j * features' j) + otherBias)) =
      ∑ j ∈ coordinates, (winnerWeight j - otherWeight j) * (features j - features' j) := by
    calc
      _ = ((∑ j ∈ coordinates, winnerWeight j * features j) -
           (∑ j ∈ coordinates, otherWeight j * features j)) -
          ((∑ j ∈ coordinates, winnerWeight j * features' j) -
           (∑ j ∈ coordinates, otherWeight j * features' j)) := by ring
      _ = _ := by
        simp only [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [hsplit]
  calc
    _ ≤ ∑ j ∈ coordinates, |(winnerWeight j - otherWeight j) * (features j - features' j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (herr j hj) (abs_nonneg _)

/-- Pairwise margins suffice to preserve a strict winner over a fixed head. -/
theorem fixed_head_argmax_preserved {ι κ : Type}
    (candidates : Finset ι) (coordinates : Finset κ)
    (weight : ι → κ → ℝ) (bias : ι → ℝ)
    (features features' error : κ → ℝ) (winner : ι)
    (herr : ∀ j ∈ coordinates, |features j - features' j| ≤ error j)
    (hmargin : ∀ i ∈ candidates, i ≠ winner →
      (∑ j ∈ coordinates, |weight winner j - weight i j| * error j) <
        (linearProjection coordinates (weight winner) features + bias winner) -
          (linearProjection coordinates (weight i) features + bias i)) :
    ∀ i ∈ candidates, i ≠ winner →
      linearProjection coordinates (weight i) features' + bias i <
        linearProjection coordinates (weight winner) features' + bias winner := by
  intro i hi hne
  have h := linear_logit_margin_sub_le coordinates (weight winner) (weight i)
    features features' error (bias winner) (bias i) herr
  dsimp only at h
  linarith [(abs_le.mp h).2, hmargin i hi hne]

/-- H70-K. For a fixed standardized affine head, a change of filler can move
the raw response from x to x'. The signed drift is the rival's gain relative
to the target. Shared means and fixed biases cancel in that drift.
For a sufficient absolute budget, `fixed_head_argmax_preserved` takes the
coordinate error `|(x' j - x j) * scale j|` on the standardized features. -/
theorem standardized_head_strict_iff_drift {ι κ : Type}
    (candidates : Finset ι) (coordinates : Finset κ)
    (weight : ι → κ → ℝ) (bias : ι → ℝ)
    (mean scale x x' : κ → ℝ) (target : ι) :
    let score := fun (z : κ → ℝ) i =>
      linearProjection coordinates (weight i) (fun j => (z j - mean j) * scale j) + bias i
    (∀ i ∈ candidates, i ≠ target → score x' i < score x' target) ↔
      ∀ i ∈ candidates, i ≠ target →
        (∑ j ∈ coordinates, (weight i j - weight target j) * ((x' j - x j) * scale j)) <
          score x target - score x i := by
  intro score
  refine forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have drift : (∑ j ∈ coordinates, (weight i j - weight target j) * ((x' j - x j) * scale j)) =
      (score x target - score x i) - (score x' target - score x' i) := by
    simp only [score, linearProjection, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [drift]
  constructor <;> intro h <;> linarith

/-- The pairwise bound is no larger than the sum of the two uniform
head budgets when every coordinate error is bounded by the same radius. -/
theorem pairwise_margin_budget_le_uniform {κ : Type} (coordinates : Finset κ)
    (winnerWeight otherWeight error : κ → ℝ) (radius : ℝ)
    (herr : ∀ j ∈ coordinates, error j ≤ radius) (hr : 0 ≤ radius) :
    (∑ j ∈ coordinates, |winnerWeight j - otherWeight j| * error j) ≤
      ((∑ j ∈ coordinates, |winnerWeight j|) + ∑ j ∈ coordinates, |otherWeight j|) * radius := by
  calc
    _ ≤ ∑ j ∈ coordinates, (|winnerWeight j| + |otherWeight j|) * radius := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ |winnerWeight j - otherWeight j| * radius :=
          mul_le_mul_of_nonneg_left (herr j hj) (abs_nonneg _)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hr
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (winnerWeight j) (-otherWeight j)
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_add_distrib]

end

end NERVA.Token
