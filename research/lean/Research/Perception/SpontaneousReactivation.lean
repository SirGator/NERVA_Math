module

public import Mathlib

@[expose] public section

/-! LR-0073. Activity after removal of all exogenous impulses in a scalar envelope. -/
namespace Research.Perception.SpontaneousReactivation

variable {x : ℕ → ℝ} {a b θ : ℝ}

/-- The interval below threshold is invariant for a strict affine envelope. -/
theorem subthreshold (first : x 0 < θ) (pos : 0 < a) (margin : a * θ + b ≤ θ)
    (step : ∀ n, x (n+1) ≤ a * x n + b) : ∀ n, x n < θ := by
  intro n
  induction n with
  | zero => exact first
  | succ n ih =>
    exact (step n).trans_lt ((add_lt_add_left (mul_lt_mul_of_pos_left ih pos) _).trans_le margin)

theorem reactivation_requires_drive (first : x 0 < θ) (pos : 0 < a)
    (step : ∀ n, x (n+1) ≤ a * x n + b) (fire : ∃ n, θ ≤ x n) :
    (1-a) * θ < b := by
  obtain ⟨n, hn⟩ := fire
  by_contra! h
  exact (subthreshold first pos (by linarith : a*θ+b ≤ θ) step n).not_ge hn

/-- At fixed positive tonic input the equilibrium is an exact boundary. -/
theorem eventual_crossing (first : x 0 < θ) (pos : 0 < a) (small : a < 1)
    (step : ∀ n, x (n+1) = a * x n + b) :
    (∃ n, θ ≤ x n) ↔ (1-a) * θ < b := by
  constructor
  · exact reactivation_requires_drive first pos (fun n => (step n).le)
  intro drive
  by_contra! no
  obtain ⟨n, hn⟩ := exists_nat_gt ((θ - x 0) / (b - (1-a)*θ))
  have gap := (div_lt_iff₀ (sub_pos.mpr drive)).mp hn
  have bound (k : ℕ) : x 0 + k * (b - (1-a)*θ) ≤ x k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [step]
      push_cast
      nlinarith [mul_pos (sub_pos.mpr small) (sub_pos.mpr (no k))]
  linarith [bound n, no n]

end Research.Perception.SpontaneousReactivation
