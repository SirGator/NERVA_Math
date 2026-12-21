module

public import Mathlib

@[expose] public section

namespace NERVA.Token.HardRouting

/-- Dispatch to the high branch at equality, as in the Token RMS predicate. -/
noncomputable def route {Y : Type*} (threshold : ℝ) (low high : ℝ → Y) (score : ℝ) : Y :=
  if threshold ≤ score then high score else low score

/-- A perturbation bounded strictly below the threshold margin preserves the route.
The bound may come from any certified perturbation estimate for the score. -/
theorem same_branch_of_margin {threshold score perturbed radius : ℝ}
    (h : |perturbed - score| ≤ radius) (margin : radius < |score - threshold|) :
    (threshold ≤ perturbed ↔ threshold ≤ score) := by
  have limits := abs_le.mp h
  by_cases side : threshold ≤ score
  · rw [abs_of_nonneg (sub_nonneg.mpr side)] at margin
    exact iff_of_true (by linarith [limits.1]) side
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge side))] at margin
    exact iff_of_false (by linarith [limits.2]) side

section Metric

variable {Y : Type*} [MetricSpace Y]

/-- At a threshold crossing, the change is bounded by the within-branch
Lipschitz cost plus the distance between branch outputs at the threshold. -/
theorem crossing_bound (low high : ℝ → Y) (threshold L x y : ℝ)
    (hlo : ∀ a b, dist (low a) (low b) ≤ L * dist a b)
    (hhi : ∀ a b, dist (high a) (high b) ≤ L * dist a b)
    (hx : x < threshold) (hy : threshold ≤ y) :
    dist (route threshold low high x) (route threshold low high y) ≤
      L * dist x y + dist (low threshold) (high threshold) := by
  have dx : dist x threshold = threshold - x := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; ring
  have dy : dist threshold y = y - threshold := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; ring
  have dxy : dist x y = y - x := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; ring
  rw [route, ite_eq_right (not_le.mpr hx), route, ite_eq_left hy]
  calc
    dist (low x) (high y) ≤
        dist (low x) (low threshold) + dist (low threshold) (high y) :=
      dist_triangle _ _ _
    _ ≤ L * dist x threshold + (dist (low threshold) (high threshold) + L * dist threshold y) :=
      add_le_add (hlo _ _) ((dist_triangle _ (high threshold) _).trans
        (add_le_add_right (hhi threshold y) _))
    _ = L * dist x y + dist (low threshold) (high threshold) := by
      rw [dx, dy, dxy]
      ring

/-- If the branch outputs agree at the switching surface, the composed
scalar router preserves their common Lipschitz bound. -/
theorem bound_of_matching_boundary (low high : ℝ → Y) (threshold L : ℝ)
    (hlo : ∀ a b, dist (low a) (low b) ≤ L * dist a b)
    (hhi : ∀ a b, dist (high a) (high b) ≤ L * dist a b)
    (hmatch : low threshold = high threshold) (x y : ℝ) :
    dist (route threshold low high x) (route threshold low high y) ≤ L * dist x y := by
  by_cases hx : threshold ≤ x <;> by_cases hy : threshold ≤ y
  · simpa only [route, ite_eq_left hx, ite_eq_left hy] using hhi x y
  · rw [dist_comm (route threshold low high x), dist_comm x y]
    simpa [hmatch] using crossing_bound low high threshold L y x hlo hhi (lt_of_not_ge hy) hx
  · simpa [hmatch] using crossing_bound low high threshold L x y hlo hhi (lt_of_not_ge hx) hy
  · simpa only [route, ite_eq_right hx, ite_eq_right hy] using hlo x y

/-- A genuine boundary mismatch permits arbitrarily small perturbations
with output change at least half the boundary gap. Only the below-threshold
branch needs a local bound against its boundary value. -/
theorem jump_witness (low high : ℝ → Y) (threshold L ε : ℝ)
    (hlo : ∀ x < threshold, dist (low x) (low threshold) ≤ L * dist x threshold)
    (hL : 0 ≤ L) (hε : 0 < ε) (gap : 0 < dist (low threshold) (high threshold)) :
    ∃ x < threshold, dist x threshold ≤ ε ∧
      dist (low threshold) (high threshold) / 2 ≤
        dist (route threshold low high x) (route threshold low high threshold) := by
  let δ := min ε (dist (low threshold) (high threshold) / (2 * (L + 1)))
  have hδ : 0 < δ := lt_min hε (div_pos gap (by positivity))
  have hx : threshold - δ < threshold := by linarith
  have hd : dist (threshold - δ) threshold = δ := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    ring
  have hlip := hlo (threshold - δ) hx
  rw [hd] at hlip
  have hcap : δ * (2 * (L + 1)) ≤ dist (low threshold) (high threshold) :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hhalf : L * δ ≤ dist (low threshold) (high threshold) / 2 := by nlinarith
  refine ⟨threshold - δ, hx, hd.trans_le (min_le_left _ _), ?_⟩
  rw [route, ite_eq_right (not_le.mpr hx), route, ite_eq_left le_rfl]
  have ht := dist_triangle (low threshold) (low (threshold - δ)) (high threshold)
  rw [dist_comm (low threshold) (low (threshold - δ))] at ht
  linarith

end Metric
end NERVA.Token.HardRouting
