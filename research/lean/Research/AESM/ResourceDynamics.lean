module

public import Mathlib

@[expose] public section

/-! LR-0077. One local resource store. Nonnegative inflow, clipping,
then actual payment. Unfunded requests are not booked as expenditure. -/
namespace Research.AESM.ResourceDynamics

noncomputable def available (cap stock inflow : ℝ) := min cap (stock+inflow)
noncomputable def overflow (cap stock inflow : ℝ) := max 0 (stock+inflow-cap)

def Admissible (cap : ℝ) (stock inflow paid : ℕ → ℝ) : Prop :=
  stock 0 ∈ Set.Icc (0:ℝ) cap ∧ ∀ t,
    0 ≤ inflow t ∧ paid t ∈ Set.Icc (0:ℝ) (available cap (stock t) (inflow t)) ∧
    stock (t+1) = available cap (stock t) (inflow t) - paid t

variable {cap : ℝ} {stock inflow paid : ℕ → ℝ}

theorem affordable {s f cost : ℝ} :
    cost ≤ available cap s f ↔ cost ≤ cap ∧ cost ≤ s+f := le_min_iff

theorem store_box (run : Admissible cap stock inflow paid) (t : ℕ) :
    stock t ∈ Set.Icc (0:ℝ) cap := by
  cases t with
  | zero => exact run.1
  | succ t =>
    obtain ⟨_,⟨a,b⟩,eq⟩ := run.2 t
    rw [eq]
    exact ⟨sub_nonneg.mpr b,(sub_le_self _ a).trans (min_le_left ..)⟩

theorem accounting (cap s f : ℝ) : available cap s f + overflow cap s f = s+f := by
  unfold available overflow
  rcases le_total cap (s+f) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h),add_zero]

theorem balance (run : Admissible cap stock inflow paid) (n : ℕ) :
    stock n + (∑ t ∈ Finset.range n, paid t) +
      (∑ t ∈ Finset.range n, overflow cap (stock t) (inflow t)) =
      stock 0 + ∑ t ∈ Finset.range n, inflow t := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linarith [(run.2 n).2.2, accounting cap (stock n) (inflow n)]

theorem spending_limit (run : Admissible cap stock inflow paid) (n : ℕ) :
    ∑ t ∈ Finset.range n, paid t ≤ stock 0 + ∑ t ∈ Finset.range n, inflow t := by
  have nonneg : 0 ≤ ∑ t ∈ Finset.range n, overflow cap (stock t) (inflow t) :=
    Finset.sum_nonneg fun _ _ => le_max_left ..
  linarith [balance run n,(store_box run n).1]

theorem global_not_local :
    ∃ a b c : ℝ, a ∈ Set.Icc (0:ℝ) 1 ∧ b ∈ Set.Icc (0:ℝ) 1 ∧ 0 < c ∧
      c ≤ available 1 a 0 + available 1 b 0 ∧ available 1 a 0 < c :=
  ⟨0,1,1,by norm_num [available]⟩

/-- Saturating payment in integer quanta. Mandatory demand may be
unfunded. The unmet amount is never counted as a payment. -/
theorem partial_payment (funds demand : ℕ) :
    funds - demand + min funds demand = funds ∧
    demand - funds + min funds demand = demand ∧
    (demand - funds = 0 ↔ demand ≤ funds) := by omega

theorem optional_after {funds mandatory optional : ℕ} (cost : 0 < optional) :
    optional ≤ funds - mandatory ↔ mandatory + optional ≤ funds := by omega

/-- Sum of received transfers over sites cannot exceed sum of reservoir
budgets. No assumption of equal access or unlimited spatial reach. -/
theorem shared_reservoir {R V : Type*} [Fintype R] [Fintype V]
    (give : R → V → ℕ) (supply : R → ℕ) (limited : ∀ r, ∑ v, give r v ≤ supply r) :
    ∑ v, ∑ r, give r v ≤ ∑ r, supply r := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun r _ => limited r

def transfer (store stock limit cap : ℕ) := min (min store limit) (cap-stock)

theorem exchange (store stock limit cap : ℕ) (fits : stock ≤ cap) :
    let sent := transfer store stock limit cap
    store - sent + (stock + sent) = store + stock ∧
      stock + sent ≤ cap ∧ sent ≤ limit := by
  dsimp only [transfer]
  omega

theorem excluded_or_full (store stock limit cap : ℕ) :
    transfer store stock limit cap = 0 ↔ store = 0 ∨ limit = 0 ∨ cap ≤ stock := by
  unfold transfer
  omega

theorem rejection_preserves {funds first next : ℕ}
    (denied : funds < first) (fits : next ≤ funds) :
    let charged := if first ≤ funds then first else 0
    charged = 0 ∧ next ≤ funds - charged := by
  simp [not_le.mpr denied, fits]

/-- Integer population ledger. Inflow is the accepted amount, excluding
overflow. Internal transfers cancel. Retirement can discard a residue,
and newborn cells start with zero balance. -/
theorem population_balance (balance supply spent discarded : ℕ → ℕ)
    (step : ∀ t, balance t + supply t = balance (t+1) + spent t + discarded t) (n : ℕ) :
    balance 0 + (∑ t ∈ Finset.range n, supply t) =
      balance n + (∑ t ∈ Finset.range n, spent t) + ∑ t ∈ Finset.range n, discarded t := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have := step n
    omega

end Research.AESM.ResourceDynamics
