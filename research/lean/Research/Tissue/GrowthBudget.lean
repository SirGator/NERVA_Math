module

public import Mathlib

@[expose] public section

/-! LR-0072. Local competition for integral resources after each proposal
has selected a source. Demand is exogenous to this one-source calculation. -/
namespace Research.Tissue.GrowthBudget

def grant (stock demand : ℕ) := min stock demand

def nextStock (cap rate stock demand : ℕ) : ℕ :=
  min cap (stock - grant stock demand + rate)

def spent (cap rate stock : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => grant stock d + spent cap rate (nextStock cap rate stock d) ds

def available (cap rate stock : ℕ) : List ℕ → ℕ
  | [] => stock
  | d :: ds => available cap rate (nextStock cap rate stock d) ds

def refill (cap rate stock : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => min rate (cap - (stock - grant stock d)) +
      refill cap rate (nextStock cap rate stock d) ds

variable (cap rate stock : ℕ) (ds : List ℕ)

theorem stock_bounded (h : stock ≤ cap) : available cap rate stock ds ≤ cap := by
  induction ds generalizing stock with
  | nil => exact h
  | cons d ds ih => exact ih _ (min_le_left _ _)

/-- Count the actual refill, including the final one when rate is positive. -/
theorem conservation (h : stock ≤ cap) :
    spent cap rate stock ds + available cap rate stock ds =
      stock + refill cap rate stock ds := by
  induction ds generalizing stock with
  | nil => simp [spent, available, refill]
  | cons d ds ih =>
    simp only [spent, available, refill]
    have recStep := ih (nextStock cap rate stock d) (min_le_left _ _)
    unfold nextStock grant at *
    omega

/-- Only gaps between windows can finance successful replacements. -/
theorem horizon_bound :
    spent cap rate stock ds ≤ stock + (ds.length - 1) * rate := by
  induction ds generalizing stock with
  | nil => simp [spent]
  | cons d ds ih =>
    cases ds with
    | nil => simp [spent, grant]
    | cons e es =>
      have h := ih (nextStock cap rate stock d)
      simp only [spent, List.length_cons, Nat.add_sub_cancel, Nat.succ_mul] at *
      unfold nextStock grant at *
      omega

/-- Minimum initial balance without the capacity limit. -/
def need (rate : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: more => d + (need rate more - rate)

/-- Test all later bursts against the capacity, even after long idle intervals. -/
def suffixesFit (cap rate : ℕ) : List ℕ → Prop
  | [] => True
  | _ :: more => need rate more ≤ cap ∧ suffixesFit cap rate more

theorem spent_le_demand : spent cap rate stock ds ≤ ds.sum := by
  induction ds generalizing stock with
  | nil => simp [spent]
  | cons d ds ih =>
    rw [spent, List.sum_cons]
    exact Nat.add_le_add (min_le_right _ _) (ih _)

/-- The backward reserve test characterizes exact service over any horizon.
A test of total demand alone can accept a burst that cannot be served. -/
theorem all_served_iff :
    spent cap rate stock ds = ds.sum ↔
      need rate ds ≤ stock ∧ suffixesFit cap rate ds := by
  induction ds generalizing stock with
  | nil => simp [spent, need, suffixesFit]
  | cons d ds ih =>
    rw [spent, List.sum_cons, need, suffixesFit]
    specialize ih (nextStock cap rate stock d)
    have h := spent_le_demand cap rate (nextStock cap rate stock d) ds
    have exactParts : grant stock d + spent cap rate (nextStock cap rate stock d) ds = d + ds.sum ↔
        grant stock d = d ∧ spent cap rate (nextStock cap rate stock d) ds = ds.sum := by
      have g : grant stock d ≤ d := min_le_right _ _
      omega
    rw [exactParts, ih]
    unfold nextStock grant
    constructor
    · rintro ⟨eq, bound, tail⟩
      exact ⟨by omega, by omega, tail⟩
    · rintro ⟨bound, limit, tail⟩
      exact ⟨by omega, by omega, tail⟩

theorem burst_counterexample :
    spent 4 1 4 [4, 3, 0, 0] = 5 ∧ spent 4 1 4 [4, 1, 1, 1] = 7 := by decide

/-- Adding an idle window can help only up to the cap. -/
theorem combine_idle (a b : ℕ) :
    nextStock cap b (nextStock cap a stock 0) 0 = nextStock cap (a+b) stock 0 := by
  unfold nextStock grant
  omega

/-- Equal supplies in aggregate cannot transfer unused stock across space. -/
theorem local_bottleneck :
    grant 5 0 + grant 1 6 < grant (5 + 1) (0 + 6) := by decide

end Research.Tissue.GrowthBudget
