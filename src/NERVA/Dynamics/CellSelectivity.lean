module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Single-cell selectivity

Distinguish a mixed finite difference from separation by one threshold.
The four arguments are responses to neither, A, B and both. All statements
use exact real arithmetic. The transition theorem concerns one scalar
state, with no second trace or input-dependent ranking reversal.
-/
@[expose] public section

namespace NERVA.Dynamics.CellSelectivity

open Real
noncomputable section

/-- Either orientation of a strict separator. -/
def separates (r a b c : ℝ) : Prop :=
  max r c < min a b ∨ max a b < min r c

theorem common_order {r a b c : ℝ}
    (h : (r ≤ a ∧ b ≤ c) ∨ (a ≤ r ∧ c ≤ b)) : ¬ separates r a b c := by
  intro separated
  unfold separates at separated
  rcases separated with s | s
  · rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact (not_lt.mpr h) ((le_max_right r c).trans_lt (s.trans_le (min_le_right a b)))
    · exact (not_lt.mpr h) ((le_max_left r c).trans_lt (s.trans_le (min_le_left a b)))
  · rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · exact (not_lt.mpr h) ((le_max_left a b).trans_lt (s.trans_le (min_le_left r c)))
    · exact (not_lt.mpr h) ((le_max_right a b).trans_lt (s.trans_le (min_le_right r c)))

/-- Two sets of afferents that agree after aggregation cannot be told
apart downstream if the rest of the state also agrees. -/
theorem aggregate {Z Y : Type} (f : Z → ℝ → Y) (z : Z)
    {a b c d : ℝ} (h : a+b = c+d) : f z (a+b) = f z (c+d) := by rw [h]

/-- A monotone activation of a scalar sum cannot solve the four-corner
task. The inputs may have either polarity, with arbitrary background. -/
theorem simultaneous {f : ℝ → ℝ} (hf : Monotone f) (z a b : ℝ) :
    ¬ separates (f z) (f (z+a)) (f (z+b)) (f (z+a+b)) := by
  apply common_order
  rcases le_total z (z+a) with h | h
  · exact Or.inl ⟨hf h, hf (add_le_add_left h b)⟩
  · exact Or.inr ⟨hf h, hf (add_le_add_left h b)⟩

/-- Histories can be arbitrarily different. If the two choices of
the final stimulus act monotonically on the same scalar state,
they cannot reverse the order of the histories. -/
theorem delayed {p q : ℝ → ℝ} (hp : Monotone p) (hq : Monotone q)
    (x y : ℝ) : ¬ separates (p x) (p y) (q x) (q y) := by
  apply common_order
  rcases le_total x y with h | h
  · exact Or.inl ⟨hp h, hq h⟩
  · exact Or.inr ⟨hp h, hq h⟩

theorem tanh_increasing : StrictMono tanh := by
  intro x y h
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh,
      div_lt_div_iff₀ (cosh_pos _) (cosh_pos _)]
  have hs := sinh_pos_iff.mpr (sub_pos.mpr h)
  rw [sinh_sub] at hs
  linarith

/-- The gate can depend arbitrarily on the new stimulus. Holding the
gate fixed for that stimulus, this includes a fully open update. -/
def update (φ : ℝ → ℝ) (m g i x : ℝ) : ℝ :=
  (1-g)*x + g * φ (m*x + i)

theorem monotone_update {φ : ℝ → ℝ} (hφ : Monotone φ) {m g : ℝ}
    (hm : 0 ≤ m) (hg : g ∈ Set.Icc (0:ℝ) 1) (i : ℝ) :
    Monotone (update φ m g i) := by
  intro x y h
  exact add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hg.2))
    (mul_le_mul_of_nonneg_left (hφ (add_le_add_left (mul_le_mul_of_nonneg_left h hm) i)) hg.1)

theorem tanh_input_gate {m : ℝ} (hm : 0 ≤ m) (u v i j x y : ℝ) :
    ¬ separates (update tanh m (sigmoid u) i x) (update tanh m (sigmoid u) i y)
      (update tanh m (sigmoid v) j x) (update tanh m (sigmoid v) j y) :=
  delayed (monotone_update tanh_increasing.monotone hm ⟨sigmoid_nonneg _, sigmoid_le_one _⟩ i)
    (monotone_update tanh_increasing.monotone hm ⟨sigmoid_nonneg _, sigmoid_le_one _⟩ j) x y

/-- A large positive interaction alone does not imply a threshold.
A ReLU cell with bias -1 fires only at the double stimulus. -/
theorem supralinear_without_separation :
    let f := fun t : ℝ => max 0 (t-1)
    f 2 - f 1 - f 1 + f 0 = 1 ∧ ¬ separates (f 0) (f 1) (f 1) (f 2) := by
  norm_num [separates, max_def, min_def]

end
end NERVA.Dynamics.CellSelectivity
