module

public import Research.LocalDynamics.ActiveScaling

@[expose] public section

namespace Research.LocalDynamics.IntrinsicUncertainty

open scoped BigOperators

open ActiveScaling (componentDisagreement oneHot tokenDisagreement)

variable {Token : Type*}

noncomputable def uncertainty (tokens : Finset Token) (p : Token → ℝ) : ℝ :=
  1 - ∑ token ∈ tokens, (p token)^2

theorem uncertainty_eq_sum (tokens : Finset Token) (p : Token → ℝ)
    (normalized : (∑ token ∈ tokens, p token) = 1) :
    uncertainty tokens p = ∑ token ∈ tokens, p token * (1 - p token) := by
  calc
    uncertainty tokens p = ∑ token ∈ tokens, (p token - (p token)^2) := by
      rw [uncertainty, Finset.sum_sub_distrib, normalized]
    _ = _ := Finset.sum_congr rfl fun _ _ => by ring

theorem uncertainty_nonneg (tokens : Finset Token) (p : Token → ℝ)
    (nonnegative : ∀ token ∈ tokens, 0 ≤ p token)
    (normalized : (∑ token ∈ tokens, p token) = 1) :
    0 ≤ uncertainty tokens p := by
  rw [uncertainty_eq_sum tokens p normalized]
  apply Finset.sum_nonneg
  intro token hm
  have bounded := Finset.single_le_sum nonnegative hm
  rw [normalized] at bounded
  exact mul_nonneg (nonnegative token hm) (sub_nonneg.mpr bounded)

/-- Squared distance from the predicted output to the realized one-hot output. -/
noncomputable def squaredOutputChange [DecidableEq Token]
    (tokens : Finset Token) (p : Token → ℝ) (outcome : Token) : ℝ :=
  ∑ token ∈ tokens, (p token - oneHot outcome token)^2

private theorem squared_output_change_formula [DecidableEq Token]
    (tokens : Finset Token) (p : Token → ℝ) {outcome : Token} (hm : outcome ∈ tokens) :
    squaredOutputChange tokens p outcome =
      (∑ token ∈ tokens, (p token)^2) + (1 - 2 * p outcome) := by
  have hp (token : Token) :
      (p token - oneHot outcome token)^2 =
        (p token)^2 + (if token = outcome then 1 - 2 * p outcome else 0) := by
    by_cases h : token = outcome
    · subst token
      simp [oneHot]
      ring
    · simp [oneHot, h]
  rw [squaredOutputChange, Finset.sum_congr rfl (fun token _ => hp token),
    Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [ite_eq_left hm]

/-- Weighting the possible squared changes by the current predictions gives
a quantity available before the true outcome is seen. -/
noncomputable def expectedSquaredOutputChange [DecidableEq Token]
    (tokens : Finset Token) (p : Token → ℝ) : ℝ :=
  ∑ outcome ∈ tokens, p outcome * squaredOutputChange tokens p outcome

theorem expected_squared_output_change_eq_uncertainty [DecidableEq Token]
    (tokens : Finset Token) (p : Token → ℝ) (normalized : (∑ token ∈ tokens, p token) = 1) :
    expectedSquaredOutputChange tokens p = uncertainty tokens p := by
  let sumSquares := ∑ token ∈ tokens, (p token)^2
  calc
    expectedSquaredOutputChange tokens p =
        ∑ outcome ∈ tokens, (p outcome * (sumSquares + 1) - 2 * (p outcome)^2) := by
      unfold expectedSquaredOutputChange
      apply Finset.sum_congr rfl
      intro outcome hm
      rw [squared_output_change_formula tokens p hm]
      unfold sumSquares
      ring
    _ = (∑ token ∈ tokens, p token) * (sumSquares + 1) - 2 * sumSquares := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = uncertainty tokens p := by rw [normalized, uncertainty, one_mul]; ring

/-- The mixture has the mean intrinsic uncertainty plus an explicit part
from disagreement between the three models. The identity is algebraic. -/
theorem mixture_uncertainty_eq_mean_add_disagreement
    (tokens : Finset Token) (first second third : Token → ℝ) :
    uncertainty tokens (fun token => (first token + second token + third token) / 3) =
      (uncertainty tokens first + uncertainty tokens second + uncertainty tokens third) / 3 +
        (2 / 9) * tokenDisagreement tokens first second third := by
  have hp (token : Token) :
      ((first token + second token + third token) / 3)^2 =
        ((first token)^2 + (second token)^2 + (third token)^2) * (1 / 3) -
          componentDisagreement (first token) (second token) (third token) * (2 / 9) := by
    unfold componentDisagreement
    ring
  simp only [uncertainty, tokenDisagreement]
  rw [Finset.sum_congr rfl (fun token _ => hp token), Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

noncomputable def rowNll (logNormalizer : ℝ) (logit : Token → ℝ) (target : Token) : ℝ :=
  logNormalizer - logit target

/-- In a given row the normalization term cancels, even when the target is
taken from another row of the same test book. -/
theorem shuffled_nll_gap_eq_logit_gap {Row : Type*} (book : Finset Row) (target : Row → Token)
    (logNormalizer : Row → ℝ) (logit : Row → Token → ℝ) (row : Row) :
    (∑ other ∈ book, (rowNll (logNormalizer row) (logit row) (target other) -
      rowNll (logNormalizer row) (logit row) (target row))) =
      ∑ other ∈ book, (logit row (target row) - logit row (target other)) := by
  apply Finset.sum_congr rfl
  intro other _
  unfold rowNll
  ring

/-- With the same logits at every prefix, averaging over all reassigned
targets produces no aggregate NLL gap. -/
theorem prefix_independent_shuffled_nll_gap_zero {Row : Type*}
    (book : Finset Row) (target : Row → Token) (logNormalizer : Row → ℝ) (logit : Token → ℝ) :
    (∑ row ∈ book, ∑ other ∈ book, (rowNll (logNormalizer row) logit (target other) -
      rowNll (logNormalizer row) logit (target row))) = 0 := by
  calc
    _ = ∑ row ∈ book, ∑ other ∈ book, (logit (target row) - logit (target other)) :=
      Finset.sum_congr rfl fun row _ =>
        shuffled_nll_gap_eq_logit_gap book target logNormalizer (fun _ => logit) row
    _ = (∑ row ∈ book, ∑ _other ∈ book, logit (target row)) -
        (∑ _row ∈ book, ∑ other ∈ book, logit (target other)) := by
      simp_rw [Finset.sum_sub_distrib]
    _ = 0 := sub_eq_zero.mpr Finset.sum_comm

end Research.LocalDynamics.IntrinsicUncertainty
