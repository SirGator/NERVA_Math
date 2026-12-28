module

public import NERVA.Development.PairedEvidence
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Local recruitment from activity and transmitted signal

Two receivers observe the same sources at the same times. A difference
that is balanced across four corners is invisible to an additive source.
A source-dependent transmission factor can remove that degeneracy.
This is a finite-window identity, not a model of recurrent convergence.
-/

@[expose] public section

namespace NERVA.Development.MixedRecruitment
open ActivityFormation PairedEvidence
noncomputable section

def alternating (z a b c : ℝ) := z - a - b + c

/-- A source observation, a response component common to both receivers
and half their response difference. -/
def trials (xs : List Observation) : List Observation :=
  xs.map fun x => (x.1, x.2.1 + x.2.2, x.2.1 - x.2.2)

/-- The difference between the two unnormalized centered recruitment scores.
Any additional differences from feedback or other events are included
in the third components of the observations. -/
theorem balanced_contrast (xs : List Observation)
    (h : (xs.map (fun x => x.2.2)).sum = 0) :
    (collect (paired (trials xs))).co - (collect (reversed (trials xs))).co =
      2 * (xs.map (fun x => x.1 * x.2.2)).sum := by
  rw [contrast]
  by_cases hn : xs = []
  · subst xs
    simp [effect, trials, collect, empty]
  have hpos : (0 : ℝ) < xs.length := by exact_mod_cast List.length_pos_iff.mpr hn
  have hc := centered (effect (trials xs))
  have sub (a b : ℝ) : a+b-(a-b) = 2*b := by ring
  have twice (ys : List Observation) (f : Observation → ℝ) :
      (ys.map (fun x => 2 * f x)).sum = 2 * (ys.map f).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  simp only [effect, trials, List.length_map, List.map_map, Function.comp_def,
    sub, mul_left_comm _ (2:ℝ), twice, h, mul_zero, sub_zero] at hc
  apply mul_left_cancel₀ hpos.ne'
  simpa only [effect, trials, List.map_map, Function.comp_def, sub, mul_left_comm _ (2:ℝ)] using hc

/-- Add any number of further observations with an identical response.
Their source activities and shared responses are unconstrained. -/
def exposures (z a b c r s t u d : ℝ) (rest : List Pair) : List Observation :=
  [(z, r, d), (a, s, -d), (b, t, -d), (c, u, d)] ++
    rest.map (fun p => (p.1, p.2, 0))

theorem four_corners (z a b c r s t u d : ℝ) (rest : List Pair) :
    let obs := trials (exposures z a b c r s t u d rest)
    (collect (paired obs)).co - (collect (reversed obs)).co =
      2 * d * alternating z a b c := by
  dsimp only
  rw [balanced_contrast]
  · simp [exposures, Function.comp_def, alternating]
    ring
  · simp [exposures, Function.comp_def]

/-- Strictly increasing release probabilities introduce a positive
mixed term even when the underlying two drives combine additively. -/
theorem gated_additive {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : ℝ → ℝ} (growth : StrictMono g) :
    alternating 0 a b (a+b) = 0 ∧
    0 < alternating (0 * g 0) (a * g a) (b * g b) ((a+b) * g (a+b)) := by
  have hx := mul_pos ha (sub_pos.mpr (growth (lt_add_of_pos_right a hb)))
  have hy := mul_pos hb (sub_pos.mpr (growth (lt_add_of_pos_left b ha)))
  unfold alternating
  constructor
  · ring
  · linarith

/-- The soft routing function of the shared runtime satisfies the
hypothesis for every finite bias and strictly positive slope. -/
theorem logistic_growth (bias : ℝ) {k : ℝ} (hk : 0 < k) :
    StrictMono (fun x : ℝ => 1 / (1 + Real.exp (-(bias + k * x)))) := by
  intro x y h
  have he := mul_lt_mul_of_pos_left h hk
  apply one_div_lt_one_div_of_lt (by positivity)
  exact add_lt_add_right (Real.exp_lt_exp.mpr (by linarith)) _

/-- Sufficient local drive for different centered scores of two receivers.
Observation times outside the four corners may have arbitrary common
responses. No property of the other sources is assumed. -/
theorem release_contrast {a b d k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hk : 0 < k) (bias r s t u : ℝ) (rest : List Pair) :
    let g := fun x : ℝ => 1 / (1 + Real.exp (-(bias + k * x)))
    let obs := trials (exposures (0*g 0) (a*g a) (b*g b) ((a+b)*g (a+b)) r s t u d rest)
    (collect (reversed obs)).co < (collect (paired obs)).co := by
  apply sub_pos.mp
  rw [four_corners]
  exact mul_pos (by positivity) (gated_additive ha hb (logistic_growth bias hk)).2

/-- If all signed, normalized scores for two recipients differ by at
most ε and the first one's leader clears the threshold by more than ε
and every competitor by more than 2ε, recruitment must agree. -/
theorem same_leader {ι : Type} (x y : ι → ℝ) (i : ι) (ε threshold : ℝ)
    (close : ∀ j, |x j - y j| ≤ ε) (eligible : threshold + ε < x i)
    (lead : ∀ j, i ≠ j → x j + 2*ε < x i) :
    threshold < y i ∧ ∀ j, i ≠ j → y j < y i := by
  have hi := (abs_le.mp (close i)).2
  constructor
  · linarith
  · intro j h
    linarith [(abs_le.mp (close j)).1, lead j h]

end
end NERVA.Development.MixedRecruitment
