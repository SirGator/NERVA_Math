module

public import NERVA.Development.ActivityFormation
public import Mathlib.Tactic.Linarith

/-!
# Centered contact evidence and a receiver's intrinsic current

The second coordinate is a paired response minus a free response. The
first result concerns the actual online co-moment recurrence in exact
arithmetic. The second part isolates a projected update of the intrinsic
current when its effect on the mean response has a bounded secant slope.
Recurrent feedback or a changing graph can disturb that response.
-/
@[expose] public section

namespace NERVA.Development.LocalBaseline
open NERVA.Development.ActivityFormation
noncomputable section

def shift (c : ℝ) (p : Pair) : Pair := (p.1, p.2 + c)

def move (c : ℝ) (s : Window) : Window := { s with my := s.my + c }

theorem translate (c : ℝ) (s : Window) (p : Pair) :
    add (move c s) (shift c p) = move c (add s p) := by
  simp only [move, shift, add]
  congr 1 <;> ring

private theorem remainder (c : ℝ) (s : Window) (ps : List Pair) :
    (ps.map (shift c)).foldl add (move c s) = move c (ps.foldl add s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, List.foldl_cons, translate, ih, List.foldl_cons]

/-- Every nonempty window moves its response mean by the full offset.
All source statistics and the co-moment are unchanged. -/
theorem observed (c : ℝ) (p : Pair) (ps : List Pair) :
    collect ((p :: ps).map (shift c)) = move c (collect (p :: ps)) := by
  have first : add empty (shift c p) = move c (add empty p) := by
    simp [empty, add, shift, move]
  unfold collect
  rw [List.map_cons, List.foldl_cons, first, remainder, List.foldl_cons]

theorem blind (c : ℝ) (ps : List Pair) :
    (collect (ps.map (shift c))).co = (collect ps).co := by
  cases ps with
  | nil => rfl
  | cons p ps => rw [observed]; rfl

def bound (B x : ℝ) : ℝ := max (-B) (min B x)

theorem projected {B t : ℝ} (ht : -B ≤ t) (ht' : t ≤ B) (x : ℝ) :
    |bound B x - t| ≤ |x - t| := by
  unfold bound
  rcases le_total x B with hx | hx
  · rw [min_eq_right hx]
    rcases le_total x (-B) with h | h
    · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr ht),
        abs_of_nonpos (sub_nonpos.mpr (h.trans ht))]
      linarith
    · rw [max_eq_right h]
  · rw [min_eq_left hx, max_eq_right (ht.trans ht'),
      abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg (sub_nonneg.mpr (ht'.trans hx))]
    linarith

/-- Target mean is a scaled mean response of a neighboring cell.
The current acts inside the neuron on the next window. -/
def update (B η target free b : ℝ) := bound B (b + η * (target - free))

/-- The measured mean at the old current differs from its fixed-point
target by a secant term plus an arbitrary error. Clipping is harmless
when the reference current lies inside the interval. This does not assume
that the slope condition holds for an arbitrary recurrent graph. -/
theorem stable {B η target free b t d e : ℝ}
    (ht : -B ≤ t) (ht' : t ≤ B)
    (hs : free - target = d * (b - t) + e)
    (hη : 0 ≤ η) (hd : η * d ≤ 1) :
    |update B η target free b - t| ≤ (1 - η*d) * |b - t| + η * |e| := by
  apply (projected ht ht' _).trans
  have h : b + η * (target - free) - t = (1 - η*d)*(b - t) + η*(-e) := by
    rw [show target - free = -(d * (b-t) + e) by linarith]
    ring
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hη, abs_of_nonneg (sub_nonneg.mpr hd)]

/-- A moving recurrent response may still allow strict improvement if
its residual is smaller than the response to the current error. -/
theorem improves {B η target free b t d e : ℝ}
    (ht : -B ≤ t) (ht' : t ≤ B)
    (hs : free - target = d * (b - t) + e)
    (hη : 0 < η) (hd : η * d ≤ 1) (he : |e| < d * |b - t|) :
    |update B η target free b - t| < |b - t| := by
  apply lt_of_le_of_lt (stable ht ht' hs hη.le hd)
  linarith [mul_lt_mul_of_pos_left he hη]

end
end NERVA.Development.LocalBaseline
