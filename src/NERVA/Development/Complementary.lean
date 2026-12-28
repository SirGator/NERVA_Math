module

public import NERVA.Development.LocalResidual
public import NERVA.Development.PairedEvidence
public import Mathlib.Analysis.Real.Sqrt

/-!
# Complementary local recruitment

A candidate with presynaptic sign p competes on its centered response
change. The selected source contributes a fraction of a one-variable
regularized fit. These identities apply to that temporary fit. They
make no linearity assumption about a spike or a recurrent retrial.
-/

@[expose] public section

namespace NERVA.Development.Complementary
open ActivityFormation LocalResidual
noncomputable section

/-- Each observation consists of a candidate v, the chosen source u and
the receiver difference r. The chosen source is centered at m. -/
def adjusted (δ m : ℝ) (xs : List Observation) : List Pair :=
  xs.map fun p => (p.1, p.2.2 - δ * (p.2.1 - m))

theorem centered_residual (δ m : ℝ) (xs : List Observation) :
    (collect (adjusted δ m xs)).co =
    (collect (before xs)).co - δ * (collect (overlap xs)).co := by
  let paired := xs.map fun p =>
    (p.1, p.2.2 - δ * (p.2.1 - m), p.2.2 - δ * p.2.1)
  have he : ∀ p ∈ paired, p.2.1 - p.2.2 = δ * m := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    dsimp
    ring
  have hc := PairedEvidence.constant_effect paired (δ*m) he
  rw [← LocalResidual.residual]
  simpa only [PairedEvidence.paired, PairedEvidence.reversed, paired, adjusted, after,
    List.map_map, Function.comp_def] using hc

/-- Polarity selects the direction of a feasible weight change. A sign
flip cancels between the coefficient and its centered regressor. -/
theorem signed_fit {p : ℝ} (hp : p^2 = 1) (η g q u : ℝ) :
    step η (p*g) q * (p*u) = step η g q * u := by
  calc
    _ = p^2 * (step η g q * u) := by unfold step; ring
    _ = _ := by rw [hp, one_mul]

def score (p g q : ℝ) := p * g / Real.sqrt q

/-- g and q describe the chosen source, a and v the other candidate.
h is the covariance of their unsigned activities. A strict threshold
must be exceeded. This includes the equality case at the boundary. -/
theorem inhibitory_threshold {v q : ℝ} (hv : 0 < v) (hq : 0 < q)
    (a h g η τ : ℝ) :
    τ < score (-1) (a - step η g q * h) v ↔
      q * (a + τ * Real.sqrt v) < η * g * h := by
  unfold score step
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr hv), div_mul_eq_mul_div]
  constructor
  · intro hlt
    have e : a + τ * Real.sqrt v < η * g * h / q := by linarith
    simpa only [mul_comm q] using (lt_div_iff₀ hq).mp e
  · intro hlt
    have e : a + τ * Real.sqrt v < η * g * h / q :=
      (lt_div_iff₀ hq).mpr (by rw [mul_comm]; exact hlt)
    linarith

/-- A nonnegative response covariance cannot recruit an inhibitory
source in this test if the unsigned sources are uncorrelated or
anticorrelated and the chosen excitatory source has a nonnegative fit. -/
theorem obstruction {v q a h g η τ : ℝ} (hv : 0 < v) (hq : 0 < q)
    (ha : 0 ≤ a) (hh : h ≤ 0) (hg : 0 ≤ g) (hη : 0 ≤ η) (hτ : 0 ≤ τ) :
    score (-1) (a - step η g q * h) v ≤ τ := by
  rw [← not_lt, inhibitory_threshold hv hq]
  exact not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη hg) hh).trans
    (mul_nonneg hq.le (add_nonneg ha (mul_nonneg hτ (Real.sqrt_nonneg _)))))

/-- Four actual observations. v=(0,1,1,2), u=(0,0,1,1). The receiver
difference increases with u but decreases with the independent part
of v. The two sources have positive covariance. -/
def exampleWindow : List Observation :=
  [(0,0,1), (1,0,0), (1,1,201/100), (2,1,101/100)]

theorem example_moments :
    (collect (before exampleWindow)).co / 4 = 1/400 ∧
    (collect (overlap exampleWindow)).co / 4 = 1/4 ∧
    (collect (exampleWindow.map fun p => (p.2.1, p.2.2))).co / 4 = 101/400 ∧
    (collect (exampleWindow.map fun p => (p.2.1, p.2.1))).co / 4 = 1/4 ∧
    (collect (exampleWindow.map fun p => (p.1, p.1))).co / 4 = 1/2 := by
  norm_num [exampleWindow, before, overlap, collect, empty, add]

/-- The selected excitatory source is already eligible before a
subtraction. The previous moments put its variance plus .01 at .26. -/
theorem example_excitation :
    1/1000000 < score 1
      ((collect (exampleWindow.map fun p => (p.2.1, p.2.2))).co / 4) (26/100) := by
  rw [example_moments.2.2.1]
  unfold score
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have hs : Real.sqrt (26/100) ≤ 1 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  linarith

/-- At gain 1/16 and penalty .01, the second source first fails the
positive threshold and then passes it with sign -1. -/
theorem example_recruits :
    score (-1) ((collect (before exampleWindow)).co / 4) (51/100) ≤ 1/1000000 ∧
    1/1000000 < score (-1)
      ((collect (adjusted (step (1/16) (101/400) (26/100)) (1/2) exampleWindow)).co / 4)
      (51/100) := by
  obtain ⟨a, h, _⟩ := example_moments
  rw [centered_residual, sub_div, mul_div_assoc, a, h]
  constructor
  · unfold score
    exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)).trans (by norm_num)
  · rw [inhibitory_threshold (by norm_num) (by norm_num)]
    have hs : Real.sqrt (51/100) ≤ 1 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    linarith

end
end NERVA.Development.Complementary
