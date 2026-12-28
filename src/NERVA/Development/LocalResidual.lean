module

public import NERVA.Development.LocalCircuit

/-!
# When timing of local formation can change the next selected source

Use the signed source activities, including the presynaptic polarity.
The free response changes locally by δ times one source, while the
paired response and all sources remain fixed. This is a linear response
model for one update. A recurrent retrial may violate those hypotheses.
-/
@[expose] public section

namespace NERVA.Development.LocalResidual
open NERVA.Development.ActivityFormation
noncomputable section

/-- Candidate, already connected source, current paired-minus-free response. -/
abbrev Observation := ℝ × ℝ × ℝ

def before (xs : List Observation) := xs.map fun p => (p.1, p.2.2)
def overlap (xs : List Observation) := xs.map fun p => (p.1, p.2.1)
def after (δ : ℝ) (xs : List Observation) := xs.map fun p => (p.1, p.2.2 - δ * p.2.1)

private theorem sum_linear {α : Type} (xs : List α) (a b : α → ℝ) (δ : ℝ) :
    (xs.map (fun x => a x - δ * b x)).sum =
    (xs.map a).sum - δ * (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Exact identity for the same online centered evidence used at recruitment,
including nonzero means and finite windows. A positive signed co-moment
between the sources reduces the competing evidence for a positive increment. -/
theorem residual (δ : ℝ) (xs : List Observation) :
    (collect (after δ xs)).co =
    (collect (before xs)).co - δ * (collect (overlap xs)).co := by
  by_cases h : xs = []
  · subst xs
    simp [before, after, overlap, collect, empty]
  have hn : (0 : ℝ) < xs.length := by exact_mod_cast List.length_pos_iff.mpr h
  have a := centered (after δ xs)
  have b := centered (before xs)
  have c := centered (overlap xs)
  have distrib (p : Observation) :
      p.1 * (p.2.2 - δ * p.2.1) = p.1 * p.2.2 - δ * (p.1 * p.2.1) := by ring
  simp only [after, before, overlap, List.length_map, List.map_map,
    Function.comp_def, distrib, sum_linear] at a b c ⊢
  apply mul_left_cancel₀ hn.ne'
  rw [mul_sub, mul_left_comm (xs.length : ℝ) δ, a, b, c]
  ring

/-- The nonnegative step is considered only for eligible positive scores.
Here g is a signed covariance and q is variance plus regularization. -/
def step (η g q : ℝ) := η * g / q

def predictedReduction (g q δ : ℝ) := 2 * δ * g - δ^2 * q

/-- Use signed source and residual pairs. For a centered update supply
both coordinates after subtracting their respective window means. -/
def loss (xs : List Pair) (ε δ : ℝ) :=
  (xs.map (fun p => (p.2 - δ*p.1)^2)).sum / xs.length + ε * δ^2

private theorem sum_square (xs : List Pair) (δ : ℝ) :
    (xs.map (fun p => (p.2 - δ*p.1)^2)).sum =
    (xs.map (fun p => p.2^2)).sum - 2*δ*(xs.map (fun p => p.1*p.2)).sum +
    δ^2 * (xs.map (fun p => p.1^2)).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem finite_window (xs : List Pair) (ε δ : ℝ) :
    loss xs ε 0 - loss xs ε δ = predictedReduction
      ((xs.map (fun p => p.1*p.2)).sum / xs.length)
      ((xs.map (fun p => p.1^2)).sum / xs.length + ε) δ := by
  unfold loss predictedReduction
  rw [sum_square xs 0, sum_square xs δ]
  ring

/-- For an unclipped update, ranking positive candidates by the squared
framework score g²/q maximizes the reduction of this regularized local
quadratic at a common learning rate in (0,2). -/
theorem reduction {q : ℝ} (hq : 0 < q) (η g : ℝ) :
    predictedReduction g q (step η g q) = η * (2-η) * (g^2/q) := by
  unfold predictedReduction step
  field_simp

theorem ranking {η g₁ g₂ q₁ q₂ : ℝ} (hη : 0 < η) (hη' : η < 2)
    (h₁ : 0 < q₁) (h₂ : 0 < q₂) :
    predictedReduction g₁ q₁ (step η g₁ q₁) <
      predictedReduction g₂ q₂ (step η g₂ q₂) ↔
      g₁^2/q₁ < g₂^2/q₂ := by
  rw [reduction h₁, reduction h₂,
      mul_lt_mul_iff_right₀ (mul_pos hη (sub_pos.mpr hη'))]

/-- Repeated updates with one source and unchanged input statistics.
There is no clipping, activity drift or change to other afferents. -/
def repeatUpdate (η v q g : ℝ) : ℕ → ℝ
  | 0 => g
  | n+1 => let r := repeatUpdate η v q g n
           r - step η r q * v

theorem geometric (η v q g : ℝ) (n : ℕ) :
    repeatUpdate η v q g n = (1-η*v/q)^n * g := by
  induction n with
  | zero => simp [repeatUpdate]
  | succ n ih =>
    simp only [repeatUpdate, ih, step, pow_succ, div_eq_mul_inv]
    ring

/-- Even in this idealized repeated-source case a small learning rate
limits how much the score of a duplicate can fall in a short pause. -/
theorem repeated_bounds {η v q g : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (hv : 0 ≤ v)
    (hq : 0 < q) (hvq : v ≤ q) (hg : 0 ≤ g) (n : ℕ) :
    (1-(n:ℝ)*η)*g ≤ repeatUpdate η v q g n ∧ repeatUpdate η v q g n ≤ g := by
  have hr : 1-η ≤ 1-η*v/q := by
    exact sub_le_sub_left ((div_le_iff₀ hq).mpr (mul_le_mul_of_nonneg_left hvq hη)) 1
  have hz : 0 ≤ 1-η*v/q := (sub_nonneg.mpr hη').trans hr
  have h : 1-(n:ℝ)*η ≤ (1-η*v/q)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      calc
        _ ≤ (1-(n:ℝ)*η)*(1-η) := by
          have hp : 0 ≤ (n:ℝ)*η^2 := by positivity
          linarith
        _ ≤ (1-η*v/q)^n*(1-η) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hη')
        _ ≤ _ := mul_le_mul_of_nonneg_left hr (pow_nonneg hz _)
  rw [geometric]
  have upper : 1-η*v/q ≤ 1 :=
    sub_le_self _ (div_nonneg (mul_nonneg hη hv) hq.le)
  exact ⟨mul_le_mul_of_nonneg_right h hg,
    mul_le_of_le_one_left hg (pow_le_one₀ hz upper)⟩

/-- At the learning rate in the timing study a duplicate starting with
evidence g still beats an orthogonal candidate starting at most at
0.95 g after sixteen updates under this effect alone. Both scores
use the same denominator and the orthogonal candidate stays fixed. -/
theorem short_pause {v q g competitor : ℝ} (hv : 0 ≤ v) (hq : 0 < q)
    (hvq : v ≤ q) (hg : 0 ≤ g) (lead : competitor ≤ 0.95 * g) :
    competitor ≤ repeatUpdate 0.003 v q g 16 := by
  have hh := (repeated_bounds (η := 0.003) (by norm_num) (by norm_num)
    hv hq hvq hg 16).1
  norm_num at hh
  linarith

end
end NERVA.Development.LocalResidual
