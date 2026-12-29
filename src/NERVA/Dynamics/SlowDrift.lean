module

public import NERVA.Dynamics.SlowCell

/-!
# Changes of the shared slow parameters at fixed driving currents

Bound the actual input to the candidate nonlinearity. The history is
arbitrary but common to the two executions. Recurrent feedback can
change that history and requires a separate argument.
-/

@[expose] public section

namespace NERVA.Dynamics.SlowDrift
open SlowCell
noncomputable section

/-- Only the product of gain and coupling is observable through this
branch when started from rest. -/
theorem effective (ρ β γ s : ℝ) (zs : List ℝ) :
    γ * run ρ β s zs = run ρ (β*γ) (γ*s) zs := by
  induction zs generalizing s with
  | nil => rfl
  | cons z zs ih =>
    change γ * run ρ β (next ρ β z s) zs =
      run ρ (β*γ) (next ρ (β*γ) z (γ*s)) zs
    rw [ih]
    congr 1
    unfold next
    ring

private theorem bounded {ρ g x z B V : ℝ} (a : 0 ≤ ρ)
    (gain : |g| ≤ (1-ρ)*V) (safe : |x| ≤ V*B)
    (hz : |z| ≤ B) : |next ρ g z x| ≤ V*B := by
  unfold next
  apply le_trans (abs_add_le ..)
  rw [abs_mul, abs_mul, abs_of_nonneg a]
  have h := mul_le_mul gain hz (abs_nonneg z) ((abs_nonneg g).trans gain)
  linarith [mul_le_mul_of_nonneg_left safe a]

private theorem change_step {ρ σ g h x y z B V D : ℝ} (s : 0 ≤ σ)
    (move : |σ-ρ| * V + |h-g| ≤ (1-σ)*D)
    (safe : |x| ≤ V*B) (prev : |y-x| ≤ D*B)
    (hz : |z| ≤ B) :
    |next σ h z y - next ρ g z x| ≤ D*B := by
  rw [show next σ h z y - next ρ g z x = σ*(y-x) + (σ-ρ)*x + (h-g)*z by
    unfold next
    ring]
  apply le_trans (abs_add_le ..)
  apply le_trans (add_le_add_left (abs_add_le ..) _)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg s]
  have b := (abs_nonneg z).trans hz
  linarith [mul_le_mul_of_nonneg_left prev s, mul_le_mul_of_nonneg_left safe (abs_nonneg (σ-ρ)),
    mul_le_mul_of_nonneg_left hz (abs_nonneg (h-g)), mul_le_mul_of_nonneg_right move b]

theorem path {ρ σ g h x y B V D : ℝ} (a : 0 ≤ ρ) (s : 0 ≤ σ)
    (gain : |g| ≤ (1-ρ)*V) (move : |σ-ρ| * V + |h-g| ≤ (1-σ)*D)
    (initial : |x| ≤ V*B) (diff : |y-x| ≤ D*B)
    (zs : List ℝ) (input : ∀ z ∈ zs, |z| ≤ B) :
    |run σ h y zs - run ρ g x zs| ≤ D*B := by
  induction zs generalizing x y with
  | nil => exact diff
  | cons z zs ih =>
    have hz := input z (List.mem_cons_self ..)
    exact ih (bounded a gain initial hz) (change_step s move initial diff hz)
      (fun z hz => input z (List.mem_cons_of_mem _ hz))

/-- The budget applies at any horizon, including inputs of constant sign. -/
theorem from_rest {ρ σ β γ b c B V D : ℝ} (a : 0 ≤ ρ) (s : 0 ≤ σ)
    (v : 0 ≤ V) (d : 0 ≤ D) (p : 0 ≤ B)
    (gain : |β*γ| ≤ (1-ρ)*V)
    (move : |σ-ρ| * V + |b*c-β*γ| ≤ (1-σ)*D)
    (zs : List ℝ) (input : ∀ z ∈ zs, |z| ≤ B) :
    |c * run σ b 0 zs - γ * run ρ β 0 zs| ≤ D*B := by
  rw [effective, effective, mul_zero, mul_zero]
  apply path a s gain move _ _ zs input
  · simpa only [abs_zero] using mul_nonneg v p
  · simpa only [sub_self, abs_zero] using mul_nonneg d p

/-- Closed-form sufficient budget for any bounded input, using the
amplitude limit of the original path. This is the runtime test in real
arithmetic. The new retention must be strictly below one. -/
theorem clipped {ρ σ β γ b c B D : ℝ} (a : 0 ≤ ρ) (r : ρ < 1)
    (s : 0 ≤ σ) (t : σ < 1) (p : 0 ≤ B)
    (move : (|σ-ρ| * (|β*γ| / (1-ρ)) + |b*c-β*γ|) / (1-σ) ≤ D)
    (zs : List ℝ) (input : ∀ z ∈ zs, |z| ≤ B) :
    |c * run σ b 0 zs - γ * run ρ β 0 zs| ≤ D*B := by
  have hr := sub_pos.mpr r
  have ht := sub_pos.mpr t
  have d : 0 ≤ D := le_trans (by positivity) move
  apply from_rest (V := |β*γ| / (1-ρ)) a s (by positivity) d p _ _ zs input
  · rw [mul_div_cancel₀ _ (ne_of_gt hr)]
  · rw [mul_comm (1-σ) D]
    exact (div_le_iff₀ ht).mp move

/-- At fixed retention and constant currents the equilibrium contrast
is exact at these stationary initial states. -/
theorem stationary {ρ : ℝ} (hr : ρ < 1) (g h z : ℝ) (n : ℕ) :
    |run ρ h (h*z/(1-ρ)) (List.replicate n z) -
     run ρ g (g*z/(1-ρ)) (List.replicate n z)| =
      |h-g| / (1-ρ) * |z| := by
  have hp := sub_pos.mpr hr
  have eq (b : ℝ) (k : ℕ) :
      run ρ b (b*z/(1-ρ)) (List.replicate k z) = b*z/(1-ρ) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change run ρ b (next ρ b z (b*z/(1-ρ))) _ = _
      rw [show next ρ b z (b*z/(1-ρ)) = b*z/(1-ρ) by
        unfold next
        field_simp
        ring]
      exact ih
  rw [eq, eq, ← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hp]
  ring

end
end NERVA.Dynamics.SlowDrift
