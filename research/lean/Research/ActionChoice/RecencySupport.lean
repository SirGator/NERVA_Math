module

public import Research.Perception.RelayTransfer

@[expose] public section

/-! A fixed motor route receives a finite set of active feature contacts.
The model compares two candidate preparations of that same route with
its weights and all other local evidence fixed. -/
namespace Research.ActionChoice.RecencySupport

open Research.Perception.RelayTransfer

def pressure {F : Type*} (w : F → ℝ) (active : Finset F) : ℝ :=
  ∑ i ∈ active, w i

variable {F : Type*} [DecidableEq F] (w : F → ℝ) (a b : Finset F)

/-- Common contacts add exactly the same pressure in both contexts. -/
theorem exclusive_difference :
    pressure w a - pressure w b = pressure w (a \ b) - pressure w (b \ a) := by
  exact Finset.sum_sdiff_sub_sum_sdiff.symm

omit [DecidableEq F] in
private theorem bounded_pressure (w : F → ℝ) (active : Finset F) (cap : ℝ)
    (bounded : ∀ i ∈ active, |w i| ≤ cap) : |pressure w active| ≤ active.card * cap := by
  calc
    |pressure w active| ≤ ∑ i ∈ active, |w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ active, cap := Finset.sum_le_sum bounded
    _ = active.card * cap := by simp

/-- A large shared response puts no lower bound on discriminability.
Each exclusive active contact contributes at most its cap to the gap. -/
theorem gap_le_exclusive (cap : ℝ) (bounded : ∀ i, |w i| ≤ cap) :
    |pressure w a - pressure w b| ≤ ((a \ b).card + (b \ a).card) * cap := by
  rw [exclusive_difference]
  calc
    |pressure w (a \ b) - pressure w (b \ a)| ≤
        |pressure w (a \ b)| + |pressure w (b \ a)| := by
      simpa using abs_sub_le (pressure w (a \ b)) 0 (pressure w (b \ a))
    _ ≤ (a \ b).card * cap + (b \ a).card * cap :=
      add_le_add (bounded_pressure w _ _ fun i _ => bounded i)
        (bounded_pressure w _ _ fun i _ => bounded i)
    _ = _ := by ring

/-- Subtracting the same baseline cannot rescue an exclusive threshold
when bounded uncertainty already exceeds the available score gap. -/
theorem no_robust_cut_below_gap (cap θ radius baseline : ℝ) (noise : 0 ≤ radius)
    (bounded : ∀ i, |w i| ≤ cap)
    (small : ((a \ b).card + (b \ a).card) * cap ≤ 2 * radius) :
    ¬ exclusive (pressure w a - baseline) (pressure w b - baseline) θ radius := by
  intro separated
  obtain ⟨low, high⟩ := (robust_cut noise).mp separated
  have limit := (le_abs_self (pressure w a - pressure w b)).trans
    ((gap_le_exclusive w a b cap bounded).trans small)
  linarith

/-- Interval for a baseline that closes the familiar early route `a`
and keeps its counterpart `b` open at a fixed threshold. `a ∩ b`
is a reference quantity only, not a feature supplied to the route. -/
theorem baseline_interval (θ radius baseline : ℝ) (noise : 0 ≤ radius) :
    exclusive (pressure w a - baseline) (pressure w b - baseline) θ radius ↔
    pressure w (a ∩ b) + pressure w (b \ a) + radius - θ < baseline ∧
      baseline ≤ pressure w (a ∩ b) + pressure w (a \ b) - radius - θ := by
  have splitA : pressure w a = pressure w (a ∩ b) + pressure w (a \ b) :=
    (Finset.sum_inter_add_sum_sdiff a b w).symm
  have splitB : pressure w b = pressure w (a ∩ b) + pressure w (b \ a) := by
    rw [Finset.inter_comm a b]
    exact (Finset.sum_inter_add_sum_sdiff b a w).symm
  rw [robust_cut noise, splitA, splitB]
  constructor <;> rintro ⟨low, high⟩ <;> constructor <;> linarith

/-- The uncorrected shared contribution can suppress both contexts,
while cancelling it restores exactly one suppression. -/
theorem cancellation_restores_cut {θ radius : ℝ} (noise : 0 ≤ radius)
    (bothClosed : θ ≤ pressure w (a ∩ b) + pressure w (b \ a) - radius)
    (bOpen : pressure w (b \ a) + radius < θ)
    (aClosed : θ ≤ pressure w (a \ b) - radius) :
    (∀ x y, |x| ≤ radius → |y| ≤ radius →
      θ ≤ pressure w a + x ∧ θ ≤ pressure w b + y) ∧
    exclusive (pressure w a - pressure w (a ∩ b))
      (pressure w b - pressure w (a ∩ b)) θ radius := by
  have splitA : pressure w (a ∩ b) + pressure w (a \ b) = pressure w a :=
    Finset.sum_inter_add_sum_sdiff a b w
  have splitB : pressure w (a ∩ b) + pressure w (b \ a) = pressure w b := by
    rw [Finset.inter_comm a b]
    exact Finset.sum_inter_add_sum_sdiff b a w
  have shared : 0 ≤ pressure w (a ∩ b) := by linarith
  constructor
  · intro x y hx hy
    rw [abs_le] at hx hy
    constructor <;> linarith
  · apply (baseline_interval w a b _ _ _ noise).mpr
    constructor <;> linarith

/-- Two different visible states can activate only one of a hundred
features each and still have the same decoded evidence for any weights. -/
theorem sparse_support_collision :
    ∃ support : Bool → Finset (Fin 100), (∀ state, (support state).card = 1) ∧
      ∀ readout : Finset (Fin 100) → ℝ, readout (support false) = readout (support true) := by
  exact ⟨fun _ => {0}, fun _ => rfl, fun _ => rfl⟩

/-- Even injective supports can alias after an additive projection. -/
theorem sparse_pressure_collision :
    ∃ a b : Finset (Fin 100), a ≠ b ∧ a.card = 1 ∧ b.card = 1 ∧
      pressure (fun _ => 1) a = pressure (fun _ => 1) b := by
  refine ⟨{0}, {1}, by decide, rfl, rfl, ?_⟩
  simp [pressure]

end Research.ActionChoice.RecencySupport
