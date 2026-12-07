import Mathlib

/-!
# Pair versus triplet local plasticity toy rules

Sources / inspiration: TRIPLET, STDP, NERVA-CORE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.TripletPlasticity

def pair (a x y : ℝ) : ℝ := a*x*y
def triplet (a b x y z : ℝ) : ℝ := a*x*y+b*x*y*z
theorem triplet_reduces_pair (a x y z : ℝ) : triplet a 0 x y z = pair a x y := by simp [triplet,pair]
theorem triplet_extra_term (a b x y z : ℝ) : triplet a b x y z-pair a x y = b*x*y*z := by unfold triplet pair; ring
theorem third_trace_sensitivity (a b x y z₁ z₂ : ℝ) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hz : z₁ < z₂) : triplet a b x y z₁ < triplet a b x y z₂ := by
  unfold triplet; have h := mul_pos (mul_pos (mul_pos hb hx) hy) (sub_pos.mpr hz); nlinarith
theorem missing_pre_zero (a b y z : ℝ) : triplet a b 0 y z = 0 := by simp [triplet]
def PairSufficiencyTarget (a b : ℝ) : Prop := ∀ x y z, triplet a b x y z = pair a x y
theorem nonzero_triplet_not_pair_sufficient (a b : ℝ) (hb : b ≠ 0) : ¬ PairSufficiencyTarget a b := by intro h; have ht := h 1 1 1; unfold triplet pair at ht; simp at ht; exact hb (by linarith)

end Knowledge.Neurobiology.TripletPlasticity
