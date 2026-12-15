module

public import Mathlib

@[expose] public section

/-! LR-0084. Each cell has its own local weighting kernel. Its support is
the observed neighborhood. Kernels may overlap; no regional partition or
population-wide activity signal is assumed. The step sizes below have
units of threshold change per observation window. -/
namespace Research.LocalDynamics.Homeostasis
open Finset

noncomputable section

variable {V : Type*} [Fintype V]

def activity (p x : V → ℝ) := ∑ i, p i*x i
structure Kernel (p : V → ℝ) : Prop where
  positive : ∀ i, 0 ≤ p i
  normalized : ∑ i, p i = 1

variable {p x y : V → ℝ} {a b d : ℝ}

theorem local_observation (agree : ∀ i, p i ≠ 0 → x i = y i) :
    activity p x = activity p y := by
  apply sum_congr rfl
  intro i _
  by_cases used : p i = 0
  · simp [used]
  rw [agree i used]

theorem band (h : Kernel p) (inside : ∀ i, x i ∈ Set.Icc a b) :
    activity p x ∈ Set.Icc a b := by
  constructor
  · calc
      a = ∑ i, p i*a := by rw [← sum_mul,h.normalized,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inside i).1 (h.positive i)
  · calc
      _ ≤ ∑ i, p i*b := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inside i).2 (h.positive i)
      _ = b := by rw [← sum_mul,h.normalized,one_mul]

theorem robust (h : Kernel p) (near : ∀ i, |x i-y i| ≤ d) :
    |activity p x - activity p y| ≤ d := by
  rw [abs_le]
  simpa [activity,mul_sub,sum_sub_distrib] using
    (band (x := fun i => x i-y i) h (fun i => abs_le.mp (near i)))

/-- The gap [low, high] is a neutral band in units of measured activity.
A step only changes the threshold that is used after the measurement. -/
def adjust (lo hi low high up down θ value : ℝ) :=
  max lo (min hi (if high < value then θ+up else if value < low then θ-down else θ))

variable {lo hi low high up down θ value : ℝ}

theorem clipped (order : lo ≤ hi) :
    adjust lo hi low high up down θ value ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _,max_le order (min_le_left _ _)⟩

theorem neutral (legal : θ ∈ Set.Icc lo hi) (normal : value ∈ Set.Icc low high) :
    adjust lo hi low high up down θ value = θ := by
  simp [adjust, not_lt_of_ge normal.2,not_lt_of_ge normal.1,
    min_eq_right legal.2,max_eq_right legal.1]

theorem overactive (legal : θ ∈ Set.Icc lo hi) (hot : high < value) (raising : 0 < up) :
    θ < adjust lo hi low high up down θ value ↔ θ < hi := by
  simp [adjust,hot,lt_min_iff,not_lt_of_ge legal.1,raising]

theorem underactive (legal : θ ∈ Set.Icc lo hi) (order : low ≤ high)
    (cold : value < low) (lowering : 0 < down) :
    adjust lo hi low high up down θ value < θ ↔ lo < θ := by
  have cool := not_lt_of_ge (cold.le.trans order)
  simp [adjust,cool,cold,max_lt_iff,not_lt_of_ge legal.2,lowering]

theorem fixed_iff (legal : θ ∈ Set.Icc lo hi) (order : low ≤ high)
    (raising : 0 < up) (lowering : 0 < down) :
    adjust lo hi low high up down θ value = θ ↔
      value ∈ Set.Icc low high ∨ high < value ∧ θ = hi ∨ value < low ∧ θ = lo := by
  rcases legal with ⟨bot,top⟩
  rcases lt_or_ge high value with hot | cool
  · have notCold := not_lt_of_ge (order.trans hot.le)
    simp only [adjust,hot,notCold,Set.mem_Icc,ite_true]
    grind
  rcases lt_or_ge value low with cold | warm
  · simp only [adjust,not_lt_of_ge cool,cold,Set.mem_Icc,ite_false,ite_true]
    grind
  simp [neutral (up := up) (down := down) (θ := θ) (lo := lo) (hi := hi)
    ⟨bot,top⟩ (low := low) (high := high) (value := value) ⟨warm,cool⟩,warm,cool]

theorem inactive_floor {drive : ℝ} (order : lo ≤ hi) (weak : drive < lo) :
    drive < adjust lo hi low high up down θ value :=
  weak.trans_le (clipped order).1

theorem hidden_extremes :
    ∃ (p x : Bool → ℝ), Kernel p ∧ activity p x = 1/2 ∧ x true = 0 ∧ x false = 1 := by
  refine ⟨fun _ => 1/2,fun i => if i then 0 else 1,⟨fun _ => by norm_num,?_⟩,?_⟩ <;>
    norm_num [activity,Fintype.sum_bool]

/-- At input one the response alternates despite a neutral band. -/
def toggle (θ : ℝ) :=
  adjust 0 2 (1/4) (3/4) 1 1 θ (if θ ≤ 1 then 1 else 0)

theorem oscillation : toggle (1/2) = 3/2 ∧ toggle (3/2) = 1/2 := by
  norm_num [toggle,adjust,max_def,min_def]

end
end Research.LocalDynamics.Homeostasis
