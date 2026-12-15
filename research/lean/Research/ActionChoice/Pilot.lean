module

public import Research.ActionChoice.Scale

@[expose] public section

/-! LR-0086. The separate short mass pilot has no dendritic
expectation array. B is the number of internal cells, not total N. -/
namespace Research.ActionChoice.Pilot
open Finset LinkStudy.Degree

def peripheral := 7*64 + 7*16

def fractionEdges (b : ℕ) := (64*b*(b-1) + 32760) / 65521

/-- Nearest-integer count at the prescribed density. The denominator
is odd, so there is no half-integer tie. -/
theorem rounded (b : ℕ) :
    let target := 64*b*(b-1)
    target ≤ 65521*fractionEdges b + 32760 ∧
    65521*fractionEdges b ≤ target + 32760 := by
  unfold fractionEdges
  omega

def emptyTargets {b} (p : Parents b) := univ.filter (fun v => (p v).card = 0)

theorem no_input {b} (p : Parents b) : b - count p ≤ (emptyTargets p).card := by
  have add : b ≤ (emptyTargets p).card + count p := by
    unfold emptyTargets count
    rw [card_filter,← sum_add_distrib]
    have h : ∀ i ∈ (univ : Finset (Fin b)),
        1 ≤ (if (p i).card = 0 then 1 else 0) + (p i).card := by
      intro i _
      split <;> omega
    simpa using sum_le_sum h
  omega

theorem fixed_empty (p : Parents 65522) (budget : count p = 242*64) :
    50034 ≤ (emptyTargets p).card := by
  have := no_input p
  rw [budget] at this
  exact this

theorem sparse_small (p : Parents 242) (budget : count p = fractionEdges 242) :
    185 ≤ (emptyTargets p).card := by
  have := no_input p
  rw [budget] at this
  exact this

theorem degree_accounting {b} (p : Parents b) (fixed : ∀ v, (p v).card = 64) :
    count p + peripheral = 64*b + 560 := by
  rw [regular_count 64 fixed, mul_comm]
  rfl

/-- A direct threshold from rest with no additional currents or
delay effects. Repeating the original current changes total dose. -/
theorem split_threshold {copies : ℕ} (pos : 0 < copies) (x level : ℚ) :
    (level ≤ x/copies ↔ copies*level ≤ x) ∧ (copies:ℚ)*(x/copies) = x := by
  have hp : (0:ℚ) < copies := by positivity
  rw [le_div_iff₀ hp,mul_comm level]
  exact ⟨Iff.rfl,by field_simp⟩

theorem single_pulse_limit {copies : ℕ} (replicas : 2 ≤ copies)
    {x : ℚ} (cap : x ≤ 195/100) : x/copies < 1 := by
  have h : (2:ℚ) ≤ copies := by exact_mod_cast replicas
  rw [div_lt_one (by linarith : 0 < (copies:ℚ))]
  linarith

theorem repeat_dose {copies : ℕ} (replicas : 2 ≤ copies) {x : ℚ} (positive : 0 < x) :
    x < (min copies 16 : ℕ) * x := by
  have high : (1:ℚ) < (min copies 16 : ℕ) := by
    exact_mod_cast (show 1 < min copies 16 by omega)
  nlinarith

end Research.ActionChoice.Pilot
