module

public import Mathlib

@[expose] public section

namespace Research.LocalDynamics.ProbeDrive

/-- Twice the unordered pair gain of a port with `visible` distinguishable
hypotheses among `candidates` current hypotheses. -/
def twiceGain (candidates visible : ℕ) : ℕ :=
  visible * (2 * candidates - visible - 1)

/-- The additive difference also makes sense at equal port sizes, including
the case where both sizes are the full candidate count. -/
theorem gain_additive_difference {n x y : ℕ} (hxy : x ≤ y) (hy : y ≤ n) :
    twiceGain n y = twiceGain n x + (y - x) * (2 * n - 1 - x - y) := by
  by_cases equal : x = y
  · subst y
    simp
  · let extra := y - x
    let remainder := 2 * n - 1 - x - y
    have hy' : y = x + extra := by dsimp only [extra]; omega
    have hfY : 2 * n - y - 1 = remainder + x := by dsimp only [remainder]; omega
    have hfX : 2 * n - x - 1 = remainder + y := by dsimp only [remainder]; omega
    calc
      twiceGain n y = y * (remainder + x) := by rw [twiceGain, hfY]
      _ = x * (remainder + y) + extra * remainder := by rw [hy']; ring
      _ = twiceGain n x + (y - x) * (2 * n - 1 - x - y) := by rw [twiceGain, hfX]

theorem gain_difference {n x y : ℕ} (hxy : x ≤ y) (hy : y ≤ n) :
    twiceGain n y - twiceGain n x = (y - x) * (2 * n - 1 - x - y) := by
  rw [gain_additive_difference hxy hy]
  omega

theorem gain_nondecreasing {n x y : ℕ} (hxy : x ≤ y) (hy : y ≤ n) :
    twiceGain n x ≤ twiceGain n y := by
  rw [gain_additive_difference hxy hy]
  exact Nat.le_add_right _ _

/-- When ports are disjoint, their visible counts sum to at most the total.
For at least two candidates, the larger port then has strictly greater gain. -/
theorem gain_strict_for_disjoint_ports {n x y : ℕ} (hn : 2 ≤ n) (hxy : x < y)
    (disjointCounts : x + y ≤ n) :
    twiceGain n x < twiceGain n y := by
  have hy : y ≤ n := by omega
  have positive : 0 < (y - x) * (2 * n - 1 - x - y) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hxy) (by omega)
  rw [gain_additive_difference hxy.le hy]
  omega

theorem gain_lt_iff_for_disjoint_ports {n x y : ℕ} (hn : 2 ≤ n)
    (disjointCounts : x + y ≤ n) :
    twiceGain n x < twiceGain n y ↔ x < y := by
  constructor
  · intro smaller
    by_contra notSmaller
    have h := gain_nondecreasing (n := n) (x := y) (y := x)
      (by omega) (by omega)
    exact (not_lt_of_ge h) smaller
  · intro smaller
    exact gain_strict_for_disjoint_ports hn smaller disjointCounts

theorem gain_eq_iff_for_disjoint_ports {n x y : ℕ} (hn : 2 ≤ n)
    (disjointCounts : x + y ≤ n) :
    twiceGain n x = twiceGain n y ↔ x = y := by
  constructor
  · intro equal
    rcases lt_trichotomy x y with left | same | right
    · have h := gain_strict_for_disjoint_ports hn left disjointCounts
      omega
    · exact same
    · have h := gain_strict_for_disjoint_ports hn right (by omega)
      omega
  · rintro rfl
    rfl

theorem gain_zero_at_most_one {n q : ℕ} (hn : n ≤ 1) :
    twiceGain n q = 0 := by
  unfold twiceGain
  have hf : q = 0 ∨ 2 * n - q - 1 = 0 := by omega
  rcases hf with h | h <;> simp [h]

theorem gain_positive {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q) (hle : q ≤ n) :
    0 < twiceGain n q :=
  Nat.mul_pos hq (by omega)

end Research.LocalDynamics.ProbeDrive
