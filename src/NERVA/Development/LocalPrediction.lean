module

public import NERVA.Development.LocalTiming

/-!
# Same-window response prediction without storing a sequence

The observation type, number of comparison signals and number of
observations are arbitrary. Compute means and co-moments using the
online recurrence of `ActivityFormation`. For each eligible source
this suffices to obtain the sum of corrections from a receiver's
linear response estimate fitted on those very same observations.
All steps use exact real arithmetic. The choice of eligible events
and changes to the graph between windows are outside the identity.
-/

@[expose] public section

namespace NERVA.Development.LocalPrediction

open ActivityFormation
noncomputable section

variable {α : Type*} {k : ℕ}

def moments (l : List α) (x y : α → ℝ) : Window :=
  collect (l.map fun a => (x a, y a))

def avg (l : List α) (x : α → ℝ) : ℝ := (moments l x x).mx

theorem totals (l : List α) (x y : α → ℝ) :
    (moments l x y).n = l.length ∧
    (moments l x y).sx = (l.map x).sum ∧
    (moments l x y).sy = (l.map y).sum ∧
    (moments l x y).xy = (l.map fun p => x p * y p).sum := by
  simpa [moments, collect, Window.xy, Window.sx, Window.sy, empty, Function.comp_def]
    using accumulated (l.map fun a => (x a, y a)) empty

theorem sum_eq (l : List α) (x : α → ℝ) :
    (l.map x).sum = (l.length : ℝ) * avg l x := by
  obtain ⟨hn,hx,_⟩ := totals l x x
  rw [← hx, Window.sx, hn, avg]

/-- Every candidate can use the comparison mean shared by the receiver. -/
theorem shared_mean (l : List α) (x y : α → ℝ) :
    (moments l x y).my = avg l y := by
  obtain ⟨hn,_,hy,_⟩ := totals l x y
  rw [Window.sy, hn, sum_eq] at hy
  cases l with
  | nil => rfl
  | cons a t =>
    apply mul_left_cancel₀ _ hy
    simp only [List.length_cons]
    positivity

theorem co (l : List α) (x y : α → ℝ) :
    (moments l x y).co =
      (l.map (fun p => x p * y p)).sum - (l.map x).sum * avg l y := by
  obtain ⟨_,hx,_,hxy⟩ := totals l x y
  rw [← hxy, Window.xy, hx, shared_mean, add_sub_cancel_right]

/-- Split the affine correction while holding the fitted slopes fixed. -/
theorem split (l : List α) (x : α → ℝ) (s : Fin k → α → ℝ)
    (u b : Fin k → ℝ) (r m : ℝ) :
    (l.map fun p => x p * (r - (m + ∑ j, b j * (s j p - u j)))).sum =
      (l.map x).sum * (r - m) -
      ∑ j, b j * ((l.map (fun p => x p * s j p)).sum - (l.map x).sum * u j) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, add_mul,
        ← sub_sub, mul_sub, Finset.mul_sum, sub_add_sub_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [List.map_cons, List.sum_cons]
    ring

/-- K separate regularized slopes, each scaled by gain / K.
When K is zero the sum below is empty. -/
def slope (l : List α) (y : α → ℝ) (s : Fin k → α → ℝ)
    (gain ε : ℝ) (j : Fin k) : ℝ :=
  (gain / k) * ((moments l (s j) y).co /
    ((moments l (s j) (s j)).co + (l.length : ℝ) * ε))

def estimate (l : List α) (y : α → ℝ) (s : Fin k → α → ℝ)
    (gain ε : ℝ) (p : α) : ℝ :=
  avg l y + ∑ j, slope l y s gain ε j * (s j p - avg l (s j))

def evidence (l : List α) (x y : α → ℝ) (s : Fin k → α → ℝ)
    (r gain ε : ℝ) : ℝ :=
  (l.length : ℝ) * avg l x * (r - avg l y) -
    ∑ j, slope l y s gain ε j * (moments l x (s j)).co

theorem without_replay (l : List α) (x y : α → ℝ) (s : Fin k → α → ℝ)
    (r gain ε : ℝ) :
    (l.map fun p => x p * (r - estimate l y s gain ε p)).sum =
      evidence l x y s r gain ε := by
  unfold evidence estimate
  rw [split l x s (fun j => avg l (s j)) (slope l y s gain ε) r (avg l y)]
  simp_rw [co, sum_eq l x]

/-- The same evidence gives the sum of the signed corrections used in
the single-contact calculation. -/
theorem signed_sum (l : List α) (x y : α → ℝ) (s : Fin k → α → ℝ)
    (sign r gain ε : ℝ) :
    (l.map fun p => LocalCircuit.correction sign (x p) r (estimate l y s gain ε p)).sum =
      sign * evidence l x y s r gain ε := by
  rw [← without_replay]
  let f := fun p => x p * (r - estimate l y s gain ε p)
  have aux (t : List α) :
      (t.map fun p => sign * f p).sum = sign * (t.map f).sum := by
    induction t with
    | nil => simp
    | cons a t ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, mul_add]
  simpa only [f, LocalCircuit.correction, mul_assoc] using aux l

/-- At the target mean, signed co-variation alone decides whether
a source can pass the normalized score threshold. The scale d is
the strictly positive regularized RMS of this source. Budget,
sample size and competition between candidates are separate checks. -/
theorem at_balance (l : List α) (x y : α → ℝ) (s : Fin k → α → ℝ)
    (sign r gain ε τ d : ℝ) (hn : 0 < l.length) (hd : 0 < d)
    (h : avg l y = r) :
    τ < sign * evidence l x y s r gain ε / (l.length : ℝ) / d ↔
      τ * d * (l.length : ℝ) <
        -sign * ∑ j, slope l y s gain ε j * (moments l x (s j)).co := by
  have hn' : 0 < (l.length : ℝ) := by positivity
  rw [lt_div_iff₀ hd, lt_div_iff₀ hn']
  simp [evidence, h]

theorem mean_only_at_balance (l : List α) (x y : α → ℝ) (s : Fin k → α → ℝ)
    (r ε : ℝ) (h : avg l y = r) : evidence l x y s r 0 ε = 0 := by
  simp [evidence, slope, h]

end
end NERVA.Development.LocalPrediction
