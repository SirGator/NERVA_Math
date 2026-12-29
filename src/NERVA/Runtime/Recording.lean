module

public import NERVA.Development.ActivityFormation

/-!
# Finite causal recordings with unequal lengths

The state may contain cells, short synaptic traces, release clocks and
feedback. Each example starts independently, with the same fixed parameters
throughout the batch. The last state of the extended path is not returned
as a continuation point. No equality of floating-point reductions is assumed.
-/

@[expose] public section

namespace NERVA.Runtime.Recording
open NERVA.Development.ActivityFormation

variable {Z X A : Type}

/-- Adjacent states, in order, one observation per transition. -/
def trajectory (step : Z → X → Z) : Z → List X → List (Z × Z)
  | _, [] => []
  | z, x :: xs => (z, step z x) :: trajectory step (step z x) xs

/-- An arbitrary suffix does not change any pair in the real recording. -/
theorem valid_rows (step : Z → X → Z) (z : Z) (xs suffix : List X) :
    (trajectory step z (xs ++ suffix)).take xs.length = trajectory step z xs := by
  induction xs generalizing z with
  | nil => simp [trajectory]
  | cons x xs ih => simp [trajectory, ih]

/-- Every sample is cropped *before* estimating centered moments. The same
result holds with evidence previously accumulated in another recording. -/
theorem same_formation (step : Z → X → Z) (features : Z × Z → Pair)
    (w : Window) (z : Z) (xs suffix : List X) :
    (((trajectory step z (xs ++ suffix)).take xs.length).map features).foldl add w =
      ((trajectory step z xs).map features).foldl add w := by
  rw [valid_rows]

/-- State and shared parameter cotangents may be carried together in A.
The first argument after the state pair is the current observation seed.
The second is the propagated cotangent from later transitions. -/
def reverse [Zero A] (step : Z → X → Z) (pull : Z × Z → A → A → A) :
    Z → List (X × A) → A
  | _, [] => 0
  | z, (x, seed) :: xs =>
    pull (z, step z x) seed (reverse step pull (step z x) xs)

/-- For an unobserved suffix, every pullback receives just two zeros.
No linearity, invertibility or contraction of the forward dynamics is needed. -/
theorem same_reverse [Zero A] (step : Z → X → Z) (pull : Z × Z → A → A → A)
    (h : ∀ p, pull p 0 0 = 0) (z : Z) (xs : List (X × A)) (suffix : List X) :
    reverse step pull z (xs ++ suffix.map fun x => (x, 0)) = reverse step pull z xs := by
  induction xs generalizing z with
  | nil =>
    simp only [List.nil_append, reverse]
    induction suffix generalizing z with
    | nil => rfl
    | cons x tail ih => simp only [List.map_cons, reverse, ih, h]
  | cons item rest ih =>
    obtain ⟨x, seed⟩ := item
    simp only [List.cons_append, reverse, ih]

noncomputable section

/-- The gate-aware Oja term before normalizing over the real transitions. -/
def oja (gate sign magnitude pre post : ℝ) :=
  gate * post * (sign * pre - magnitude * post)

/-- Keeping both the sum and the count protects the batch normalization. -/
def evidence (term : Z × Z → ℝ) (rows : List (Z × Z)) :=
  ((rows.map term).sum, rows.length)

theorem same_evidence (step : Z → X → Z) (term : Z × Z → ℝ)
    (z : Z) (xs suffix : List X) :
    evidence term ((trajectory step z (xs ++ suffix)).take xs.length) =
      evidence term (trajectory step z xs) := by
  rw [valid_rows]

/-- A zero source does not justify counting a fabricated local observation. -/
theorem spurious_oja : oja (1/2) 1 (1/2) 0 (1/2) = -(1/16) := by
  norm_num [oja]

/-- A zero seed *before* the last target does not justify truncating
backpropagation. Half of the incoming cotangent flows one step back. -/
theorem masked_prompt (step : Z → X → Z) (z : Z) (x y : X) :
    reverse step (fun _ (a b : ℝ) => (a+b)/2) z [(x,0),(y,1)] = 1/4 := by
  norm_num [reverse]

end
end NERVA.Runtime.Recording
