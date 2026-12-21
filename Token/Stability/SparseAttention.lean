/-
# Selection stability for hard top-k attention

The model uses real-valued scores. A boundary margin bounds changes in
membership, while score ordering within either partition may change.
-/
import Token.Stability.Attention

namespace NERVA.Token

/-- A strict top-k set has the requested size and beats every omitted key
across the selection boundary. Ties within either partition are allowed. -/
def StrictTopK {ι : Type} (visible selected : Finset ι) (k : ℕ)
    (score : ι → ℝ) : Prop :=
  selected ⊆ visible ∧ selected.card = k ∧
    ∀ i ∈ selected, ∀ j ∈ visible, j ∉ selected → score j < score i

/-- A strict boundary margin dominates independent score perturbations. -/
theorem strictTopK_preserved {ι : Type} (visible selected : Finset ι) (k : ℕ)
    (score score' error : ι → ℝ) (hselected : selected ⊆ visible)
    (hcard : selected.card = k)
    (herror : ∀ i ∈ visible, |score i - score' i| ≤ error i)
    (hmargin : ∀ i ∈ selected, ∀ j ∈ visible, j ∉ selected →
      error i + error j < score i - score j) :
    StrictTopK visible selected k score' := by
  refine ⟨hselected, hcard, ?_⟩
  intro i hi j hj hjout
  linarith [(abs_le.mp (herror i (hselected hi))).2,
    (abs_le.mp (herror j hj)).1, hmargin i hi j hj hjout]

/-- Every weakly ranked top-k result agrees with the strict set, regardless
of the rule used to rank ties. -/
theorem StrictTopK.eq_of_ranked {ι : Type} {visible selected candidate : Finset ι}
    {k : ℕ} {score : ι → ℝ} (hstrict : StrictTopK visible selected k score)
    (hsubset : candidate ⊆ visible) (hcard : candidate.card = k)
    (hrank : ∀ j ∈ candidate, ∀ i ∈ visible, i ∉ candidate → score i ≤ score j) :
    selected = candidate := by
  classical
  have hsize : selected.card = candidate.card := hstrict.2.1.trans hcard.symm
  apply Finset.eq_of_subset_of_card_le _ hsize.ge
  by_contra h
  obtain ⟨i, hi, hiout⟩ := Finset.not_subset.mp h
  have hreverse : ¬ candidate ⊆ selected := fun hsub =>
    hiout ((Finset.eq_of_subset_of_card_le hsub hsize.le).symm ▸ hi)
  obtain ⟨j, hj, hjout⟩ := Finset.not_subset.mp hreverse
  exact (not_lt_of_ge (hrank j hj i (hstrict.1 hi) hiout))
    (hstrict.2.2 i hi j (hsubset hj) hjout)

/-- Within a uniform score-error budget smaller than half the boundary
gap, even an independently selected top-k set stays fixed. -/
theorem topK_eq_of_uniform_score_error {ι : Type}
    (visible selected candidate : Finset ι) (k : ℕ)
    (score score' : ι → ℝ) (error : ℝ)
    (hselected : selected ⊆ visible) (hcandidate : candidate ⊆ visible)
    (hsize : selected.card = k) (hcsize : candidate.card = k)
    (herr : ∀ i ∈ visible, |score i - score' i| ≤ error)
    (hgap : ∀ i ∈ selected, ∀ j ∈ visible, j ∉ selected →
      2 * error < score i - score j)
    (hrank : ∀ j ∈ candidate, ∀ i ∈ visible, i ∉ candidate → score' i ≤ score' j) :
    selected = candidate := by
  apply (strictTopK_preserved visible selected k score score' (fun _ => error)
    hselected hsize herr ?_).eq_of_ranked hcandidate hcsize hrank
  intro i hi j hj hjout
  simpa only [two_mul] using hgap i hi j hj hjout

/-- Top-1 returns the selected value independently of the score. -/
theorem singleton_attention_eq_value {ι : Type} (score value : ι → ℝ) (i : ι) :
    (∑ j ∈ ({i} : Finset ι), maskedSoftmax ({i} : Finset ι) score j * value j) =
      value i := by
  classical
  simp [maskedSoftmax, (Real.exp_pos (score i)).ne']

/-- With two tied scores, any positive radius allows a perturbation
that strictly favors either key. No positive uniform stability radius
follows from a deterministic tie-breaking rule alone. -/
theorem tied_pair_can_reverse (score : Bool → ℝ) (radius : ℝ)
    (htie : score false = score true) (hradius : 0 < radius) :
    ∀ preferred : Bool, ∃ perturbed : Bool → ℝ,
      (∀ i, |score i - perturbed i| < radius) ∧
        perturbed (!preferred) < perturbed preferred := by
  intro preferred
  refine ⟨fun i => if i = preferred then score i + radius / 2 else score i, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · rw [show score i - (score i + radius / 2) = -(radius / 2) by ring,
        abs_neg, abs_of_pos (by linarith : 0 < radius / 2)]
      linarith
    · simpa using hradius
  · cases preferred <;> simp [htie] <;> linarith

noncomputable section

/-- Scalar softmax attention readout on a set of keys. -/
def attentionReadout {ι : Type} (keys : Finset ι) (score value : ι → ℝ) : ℝ :=
  ∑ i ∈ keys, maskedSoftmax keys score i * value i

/-- The preferred key is strictly selected exactly when its positional
advantage beats each rival's content advantage. -/
theorem strictTopOne_additiveBias_iff {ι : Type} [DecidableEq ι]
    (visible : Finset ι) (preferred : ι) (content bias : ι → ℝ)
    (hvisible : preferred ∈ visible) :
    StrictTopK visible {preferred} 1 (fun i => content i + bias i) ↔
      ∀ j ∈ visible, j ≠ preferred → content j - content preferred < bias preferred - bias j := by
  constructor
  · intro h j hj hne
    have ranked := h.2.2 preferred (by simp) j hj (by simpa using hne)
    linarith
  · intro margin
    refine ⟨by simpa using hvisible, by simp, ?_⟩
    intro i hi j hj hout
    have heq : i = preferred := Finset.mem_singleton.mp hi
    subst i
    have ranked := margin j hj (by simpa using hout)
    linarith

/-- If the positional gap dominates twice the uniform content bound,
any ranked singleton selects the preferred value. -/
theorem topOne_readout_eq_of_biasGap {ι : Type} [DecidableEq ι]
    (visible selected : Finset ι) (preferred : ι) (content bias value : ι → ℝ)
    (bound : ℝ) (hvisible : preferred ∈ visible)
    (hcontent : ∀ i ∈ visible, |content i| ≤ bound)
    (hgap : ∀ j ∈ visible, j ≠ preferred → 2 * bound < bias preferred - bias j)
    (hsub : selected ⊆ visible) (hsize : selected.card = 1)
    (hrank : ∀ j ∈ selected, ∀ i ∈ visible, i ∉ selected →
      content i + bias i ≤ content j + bias j) :
    attentionReadout selected (fun i => content i + bias i) value = value preferred := by
  have strict := (strictTopOne_additiveBias_iff visible preferred content bias hvisible).2
    (fun j hj hne => by
      linarith [(abs_le.mp (hcontent j hj)).2,
        (abs_le.mp (hcontent preferred hvisible)).1, hgap j hj hne])
  rw [← strict.eq_of_ranked hsub hsize hrank]
  exact singleton_attention_eq_value _ _ _

/-- The uniform content bound is sharp as a worst-case criterion.
If the gap is at most twice the bound, some admissible content makes
the rival tie with or outrank the preferred key. -/
theorem rival_can_match_of_biasGap_le {ι : Type} [DecidableEq ι]
    (preferred rival : ι) (hne : rival ≠ preferred) (bias : ι → ℝ)
    (bound : ℝ) (hnonneg : 0 ≤ bound)
    (hgap : bias preferred - bias rival ≤ 2 * bound) :
    ∃ content : ι → ℝ, (∀ i, |content i| ≤ bound) ∧
      content preferred + bias preferred ≤ content rival + bias rival := by
  refine ⟨fun i => if i = preferred then -bound else bound, ?_, ?_⟩
  · intro i
    by_cases h : i = preferred <;> simp [h, abs_of_nonneg hnonneg]
  · simp [hne]
    linarith

/-- Probability assigned to discarded keys before renormalization. -/
def discardedAttentionMass {ι : Type} [DecidableEq ι] (visible selected : Finset ι)
    (score : ι → ℝ) : ℝ :=
  ∑ i ∈ visible \ selected, maskedSoftmax visible score i

private theorem attentionReadout_eq_ratio {ι : Type} (keys : Finset ι)
    (score value : ι → ℝ) :
    attentionReadout keys score value =
      (∑ i ∈ keys, Real.exp (score i) * value i) / ∑ i ∈ keys, Real.exp (score i) := by
  rw [Finset.sum_div]
  unfold attentionReadout maskedSoftmax
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Dense attention is a mixture of the conditional readouts on the kept
and discarded sets. An empty discarded set has weight zero. -/
theorem attentionReadout_split {ι : Type} [DecidableEq ι]
    (visible selected : Finset ι) (score value : ι → ℝ)
    (hsub : selected ⊆ visible) (hne : selected.Nonempty) :
    attentionReadout visible score value =
      (1 - discardedAttentionMass visible selected score) * attentionReadout selected score value +
        discardedAttentionMass visible selected score *
          attentionReadout (visible \ selected) score value := by
  let discarded := visible \ selected
  let weight (keys : Finset ι) := ∑ i ∈ keys, Real.exp (score i)
  let weighted (keys : Finset ι) := ∑ i ∈ keys, Real.exp (score i) * value i
  have hw : weight discarded + weight selected = weight visible := Finset.sum_sdiff hsub
  have hv : weighted discarded + weighted selected = weighted visible := Finset.sum_sdiff hsub
  have hp (keys : Finset ι) (h : keys.Nonempty) : 0 < weight keys :=
    Finset.sum_pos (fun i _ => Real.exp_pos (score i)) h
  have hmass : discardedAttentionMass visible selected score = weight discarded / weight visible := by
    simp only [discardedAttentionMass, maskedSoftmax, ← Finset.sum_div]
    rfl
  simp only [attentionReadout_eq_ratio, hmass]
  change weighted visible / weight visible =
    (1 - weight discarded / weight visible) * (weighted selected / weight selected) +
      (weight discarded / weight visible) * (weighted discarded / weight discarded)
  by_cases hd : discarded.Nonempty
  · have hs := (hp selected hne).ne'
    have htotal := (hp visible (hne.mono hsub)).ne'
    have hdrop := (hp discarded hd).ne'
    field_simp [hs, htotal, hdrop]
    rw [← hw, ← hv]
    ring
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hd
    have hz : weight discarded = 0 := by simp [weight, hempty]
    have hz' : weighted discarded = 0 := by simp [weighted, hempty]
    simp [hz, hz', ← hv, ← hw]

/-- Top-k context error in one value coordinate is bounded by the omitted
dense probability times the range of that coordinate. The result holds
for any nonempty selected subset, including a score-ranked top-k set. -/
theorem attentionReadout_truncation_error {ι : Type} [DecidableEq ι]
    (visible selected : Finset ι) (score value : ι → ℝ) (lower upper : ℝ)
    (hsub : selected ⊆ visible) (hne : selected.Nonempty)
    (hvalue : ∀ i ∈ visible, lower ≤ value i ∧ value i ≤ upper) :
    |attentionReadout visible score value - attentionReadout selected score value| ≤
      discardedAttentionMass visible selected score * (upper - lower) := by
  let discarded := visible \ selected
  let mass := discardedAttentionMass visible selected score
  have hmass : 0 ≤ mass := Finset.sum_nonneg fun i _ => maskedSoftmax_nonneg visible score i
  rw [attentionReadout_split visible selected score value hsub hne]
  change |(1 - mass) * attentionReadout selected score value +
    mass * attentionReadout discarded score value - attentionReadout selected score value| ≤ _
  rw [show (1 - mass) * attentionReadout selected score value +
    mass * attentionReadout discarded score value - attentionReadout selected score value =
      mass * (attentionReadout discarded score value - attentionReadout selected score value)
      by ring, abs_mul, abs_of_nonneg hmass]
  by_cases hd : discarded.Nonempty
  · have hb (keys : Finset ι) (hkeys : keys ⊆ visible) (hn : keys.Nonempty) :=
      weighted_readout_mem_interval keys (maskedSoftmax keys score) value lower upper
        (fun i _ => maskedSoftmax_nonneg keys score i) (sum_maskedSoftmax keys score hn)
        (fun i hi => hvalue i (hkeys hi))
    have hkept := hb selected hsub hne
    have hdrop := hb discarded Finset.sdiff_subset hd
    apply mul_le_mul_of_nonneg_left _ hmass
    apply abs_le.mpr
    change -(upper - lower) ≤ attentionReadout discarded score value -
      attentionReadout selected score value ∧
        attentionReadout discarded score value - attentionReadout selected score value ≤ upper - lower
    unfold attentionReadout
    constructor <;> linarith [hkept.1, hkept.2, hdrop.1, hdrop.2]
  · have hz : mass = 0 := by
      change ∑ i ∈ discarded, maskedSoftmax visible score i = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hd, Finset.sum_empty]
    rw [show discardedAttentionMass visible selected score = mass from rfl, hz, zero_mul, zero_mul]

end

end NERVA.Token
