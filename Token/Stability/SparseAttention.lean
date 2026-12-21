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

end NERVA.Token
