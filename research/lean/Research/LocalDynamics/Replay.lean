module

public import Research.Perception.SpontaneousReactivation
public import Research.Temporal.Plasticity

@[expose] public section

/-! LR-0084. An autonomous threshold crossing, the identity of a
sequence and an update caused by that sequence are distinct claims. -/
namespace Research.LocalDynamics.Replay
open Perception.SpontaneousReactivation Temporal.Plasticity

theorem isolated_quiet {x : ℕ → ℝ} {a θ : ℝ} (start : x 0 < θ)
    (positive : 0 < θ) (rate : a ∈ Set.Ioo (0:ℝ) 1)
    (step : ∀ n, x (n+1) ≤ a*x n) : ∀ n, x n < θ :=
  subthreshold (b := 0) start rate.1
    (by nlinarith [mul_lt_mul_of_pos_right rate.2 positive]) (by simpa using step)

theorem selective_crossing {x y : ℕ → ℝ} {a u v θ : ℝ}
    (startX : x 0 < θ) (startY : y 0 < θ) (rate : a ∈ Set.Ioo (0:ℝ) 1)
    (xstep : ∀ n, x (n+1) = a*x n + u) (ystep : ∀ n, y (n+1) = a*y n + v) :
    ((∃ n, θ ≤ x n) ∧ ¬∃ n, θ ≤ y n) ↔ v ≤ (1-a)*θ ∧ (1-a)*θ < u := by
  rw [eventual_crossing startX rate.1 rate.2 xstep,
    eventual_crossing startY rate.1 rate.2 ystep,not_lt,and_comm]

/-- Identity is checked at the level of ordered tokens. Removing an idle
slot preserves that order but may still change local timing. -/
def sequenceOf (slots : List (Option ℕ)) := slots.filterMap id

theorem same_order_different_update :
    sequenceOf [some 1, some 2] = sequenceOf [some 1, none, some 2] ∧
    addPair 0 1 1 0 1 2 = 1 ∧ addPair 0 1 1 0 2 2 = 0 := by
  exact ⟨rfl,by norm_num [addPair]⟩

theorem same_counts :
    ∃ a b : List ℕ, a.Perm b ∧ a ≠ b ∧ a.head? ≠ b.head? :=
  ⟨[1,2],[2,1],List.Perm.swap _ _ _,by decide,by decide⟩

noncomputable section

/-- Only confirmed pre/post pair events are counted here. No negative
pairs, other potentiation, renormalization or forgetting in this model. -/
def strengthen (w gain cap : ℝ) : ℕ → ℝ
  | 0 => w
  | n+1 => min cap (strengthen w gain cap n + gain)

theorem accumulated {w gain cap : ℝ} (fits : w ≤ cap) (pos : 0 ≤ gain) (n : ℕ) :
    strengthen w gain cap n = min cap (w + n*gain) := by
  induction n with
  | zero => simp [strengthen,min_eq_right fits]
  | succ n ih =>
    rw [strengthen,ih]
    push_cast
    rw [← min_add_add_right]
    simp only [add_mul,one_mul,← add_assoc]
    rw [← min_assoc,min_eq_left (le_add_of_nonneg_right pos)]

theorem enough_pairs {w gain cap θ : ℝ} (fits : w ≤ cap) (pos : 0 ≤ gain) (n : ℕ) :
    θ ≤ strengthen w gain cap n ↔ θ ≤ cap ∧ θ-w ≤ n*gain := by
  rw [accumulated fits pos,le_min_iff]
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h,by linarith⟩

theorem false_trace :
    strengthen 0 0.25 1 4 = 1 ∧ strengthen 0 0.25 1 0 = 0 := by
  norm_num [strengthen]

end
end Research.LocalDynamics.Replay
