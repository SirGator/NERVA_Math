module

public import NERVA.Dynamics.BindingInteraction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Transplanting cells in a two-history, two-query experiment

The same intervention replaces a subset of cells by their state under
the other history. Each entry is the signed logit difference for the
same two labels, before and after the intervention. A pair of changes
in one column alone need not reverse the interaction.
-/
@[expose] public section
namespace NERVA.Dynamics.ContextBinding.Transfer

noncomputable section

/-- Average drop of the score in the four original target directions. -/
def drop (a b c d u v w z : ℝ) : ℝ :=
  ((a-u) + (v-b) + (w-c) + (d-z)) / 4

variable {a b c d u v w z m n : ℝ}

theorem difference (a b c d u v w z : ℝ) :
    4 * drop a b c d u v w z =
      interaction a b c d - interaction u v w z := by
  unfold drop interaction
  ring

/-- A separate history effect plus a separate query effect has zero drop. -/
theorem additive_drop (h : additive (a-u) (b-v) (c-w) (d-z)) :
    drop a b c d u v w z = 0 := by
  have eq := additive_iff.mp h
  unfold interaction at eq
  unfold drop
  linarith

/-- A correct decision square with margin m, transformed into the opposite
square with margin n, loses at least m+n per entry on average. -/
theorem switch_bound (ha : m ≤ a) (hb : b ≤ -m) (hc : c ≤ -m) (hd : m ≤ d)
    (hu : u ≤ -n) (hv : n ≤ v) (hw : n ≤ w) (hz : z ≤ -n) :
    m + n ≤ drop a b c d u v w z := by
  have before := margin ha hb hc hd
  have swap : 4*n ≤ interaction v u z w := margin hv hu hz hw
  have eq := difference a b c d u v w z
  unfold interaction at before swap eq
  linarith

/-- A full transfer at a positive margin needs a query-dependent change
in how the two histories differ. -/
theorem nonadditive (hm : 0 < m+n)
    (ha : m ≤ a) (hb : b ≤ -m) (hc : c ≤ -m) (hd : m ≤ d)
    (hu : u ≤ -n) (hv : n ≤ v) (hw : n ≤ w) (hz : z ≤ -n) :
    ¬ additive (a-u) (b-v) (c-w) (d-z) := by
  intro h
  exact hm.not_ge ((switch_bound ha hb hc hd hu hv hw hz).trans_eq (additive_drop h))

/-- The measured discrepancy from adding individual drops is large
whenever the whole set reverses the square and the signed sum falls short.
No independence of neurons or linearity of the dynamics is assumed. -/
theorem residual {ι : Type*} (s : Finset ι) (individual : ι → ℝ)
    (ha : m ≤ a) (hb : b ≤ -m) (hc : c ≤ -m) (hd : m ≤ d)
    (hu : u ≤ -n) (hv : n ≤ v) (hw : n ≤ w) (hz : z ≤ -n) :
    m + n - ∑ i ∈ s, individual i ≤
      |drop a b c d u v w z - ∑ i ∈ s, individual i| :=
  (sub_le_sub_right (switch_bound ha hb hc hd hu hv hw hz) _).trans (le_abs_self _)

/-- If no one-cell drop exceeds a budget, the discrepancy must cover
the part of the transfer margin outside the combined budget. -/
theorem budget {ι : Type*} (s : Finset ι) (f : ι → ℝ) {limit : ℝ}
    (bound : ∀ i ∈ s, f i ≤ limit)
    (ha : m ≤ a) (hb : b ≤ -m) (hc : c ≤ -m) (hd : m ≤ d)
    (hu : u ≤ -n) (hv : n ≤ v) (hw : n ≤ w) (hz : z ≤ -n) :
    m + n - s.card * limit ≤
      |drop a b c d u v w z - ∑ i ∈ s, f i| := by
  have sm : ∑ i ∈ s, f i ≤ ∑ _i ∈ s, limit := Finset.sum_le_sum bound
  rw [Finset.sum_const, nsmul_eq_mul] at sm
  exact (sub_le_sub_left sm (m+n)).trans (residual s f ha hb hc hd hu hv hw hz)

end
end NERVA.Dynamics.ContextBinding.Transfer
