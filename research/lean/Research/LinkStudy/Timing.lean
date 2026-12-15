module

public import Mathlib

@[expose] public section

/-! LR-0083. Signed integer offsets in microseconds. Delays along one
specified route add without reset, alternate routes or new event selection. -/
namespace Research.LinkStudy.Timing
open Finset

def inside (center radius t : ℤ) := |t-center| ≤ radius
instance (center radius t : ℤ) : Decidable (inside center radius t) := by
  unfold inside
  infer_instance

def drift (start : ℤ) (δ : ℕ → ℤ) (h : ℕ) := start + ∑ i ∈ range h, δ i
def budget (b j : ℤ) (h : ℕ) := b + h*j

theorem change_of_time (start step : ℤ) (δ : ℕ → ℤ) (h : ℕ) :
    start + ∑ i ∈ range h, (step + δ i) = h*step + drift start δ h := by
  simp [drift,sum_add_distrib]
  ring

theorem cumulative (h : ℕ) {start b : ℤ} {δ j : ℕ → ℤ}
    (initial : |start| ≤ b) (bounded : ∀ i < h, |δ i| ≤ j i) :
    |drift start δ h| ≤ b + ∑ i ∈ range h, j i := by
  apply (abs_add_le ..).trans
  exact add_le_add initial ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun i hi => bounded i (mem_range.mp hi)))

theorem worst (h : ℕ) {start b j : ℤ} {δ : ℕ → ℤ}
    (initial : |start| ≤ b) (bounded : ∀ i < h, |δ i| ≤ j) :
    |drift start δ h| ≤ budget b j h := by
  simpa [budget] using cumulative (j := fun _ => j) h initial bounded

/-- Sharp if all positive endpoint deviations are jointly admissible. -/
theorem covers_iff (h : ℕ) {b j : ℤ} (launch : 0 ≤ b) (perHop : 0 ≤ j) (radius : ℤ) :
    (∀ start δ, |start| ≤ b → (∀ i < h, |δ i| ≤ j) → |drift start δ h| ≤ radius) ↔
      budget b j h ≤ radius := by
  constructor
  · intro covers
    have test := covers b (fun _ => j) (abs_of_nonneg launch).le
      (fun _ _ => (abs_of_nonneg perHop).le)
    simpa [drift,budget] using (le_abs_self _).trans test
  · exact fun within _ _ initial bounded => (worst h initial bounded).trans within

theorem interval (c r t : ℤ) : inside c r t ↔ c-r ≤ t ∧ t ≤ c+r := by
  rw [inside,abs_le]
  omega

theorem separated_iff {x y r s : ℤ} (order : x ≤ y) (left : 0 ≤ r) (right : 0 ≤ s) :
    (¬ ∃ t, inside x r t ∧ inside y s t) ↔ r+s < y-x := by
  simp only [interval]
  constructor
  · intro no
    by_contra! h
    exact no ⟨max x (y-s),by omega⟩
  · rintro h ⟨t,_,_⟩
    omega

theorem adjacent {D b j : ℤ} (positive : 0 < D) (launch : 0 ≤ b) (perHop : 0 ≤ j)
    (h : ℕ) :
    (¬ ∃ t, inside (h*D) (budget b j h) t ∧
      inside ((h+1:ℕ)*D) (budget b j (h+1)) t) ↔
      2*b + (2*(h:ℤ)+1)*j < D := by
  rw [separated_iff]
  · unfold budget
    push_cast
    constructor <;> intro k <;> nlinarith
  · push_cast
    linarith
  · unfold budget; positivity
  · unfold budget; positivity

theorem same_direction (j : ℤ) (h : ℕ) :
    drift 0 (fun _ => j) h = h*j := by simp [drift]

theorem cancellation {j : ℤ} (late : 0 < j) :
    ∃ δ, drift 0 δ 1 = j ∧ drift 0 δ 2 = 0 ∧ ¬inside 0 0 (drift 0 δ 1) := by
  refine ⟨fun i => if i = 0 then j else -j,?_⟩
  simp [drift,sum_range_succ,interval]
  omega

end Research.LinkStudy.Timing
