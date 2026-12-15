module

public import Research.AESM.ResourceDynamics

@[expose] public section

/-! LR-0077. Cap on simultaneity, cumulative expenditure and convergence
are three distinct requirements. A maintenance bound requires full payment. -/
namespace Research.AESM.EnergeticStability

open ResourceDynamics

variable {cap : ℝ} {stock inflow paid : ℕ → ℝ}

theorem paid_mass (run : Admissible cap stock inflow paid) (t count : ℕ)
    {unit : ℝ} (pos : 0 < unit) (covered : count * unit ≤ paid t) :
    (count : ℝ) ≤ cap/unit := by
  rw [le_div_iff₀ pos]
  exact covered.trans (((run.2 t).2.1.2).trans (min_le_left ..))

theorem cumulative_events (run : Admissible cap stock inflow paid) (count : ℕ → ℕ)
    {unit : ℝ} (pos : 0 < unit) (covers : ∀ t, count t * unit ≤ paid t) (n : ℕ) :
    ((∑ t ∈ Finset.range n, count t) : ℕ) ≤
      (stock 0 + ∑ t ∈ Finset.range n, inflow t) / unit := by
  rw [le_div_iff₀ pos]
  push_cast
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun i _ => covers i).trans (spending_limit run n)

theorem deficit_horizon (run : Admissible cap stock inflow paid) {δ : ℝ}
    (deficit : 0 < δ) (n : ℕ) (sustained : ∀ i < n, inflow i + δ ≤ paid i) :
    (n:ℝ) ≤ stock 0 / δ := by
  have h := (Finset.sum_le_sum (s:=Finset.range n)
    (fun i hi => sustained i (Finset.mem_range.mp hi))).trans (spending_limit run n)
  simp [Finset.sum_add_distrib] at h
  rw [le_div_iff₀ deficit]
  linarith

theorem saturated_step {cap income cost : ℝ} (pos : 0 ≤ cost)
    (room : cost ≤ cap) (renew : cost ≤ income) :
    Admissible cap (fun _ => cap-cost) (fun _ => income) (fun _ => cost) := by
  have eq : available cap (cap-cost) income = cap := min_eq_left (by linarith)
  refine ⟨⟨by linarith,by linarith⟩, fun _ => ?_⟩
  rw [eq]
  exact ⟨pos.trans renew,⟨pos,room⟩,rfl⟩

/-- Without ongoing maintenance, one birth with unit cost is fundable
each epoch indefinitely even with storage capacity one. -/
theorem renewable_unbounded :
    ∃ count : ℕ → ℕ, Admissible 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) ∧
      (∀ t, count (t+1) = count t + 1) ∧ ∀ bound, ∃ t, bound < count t := by
  refine ⟨id,?_,fun _ => rfl, fun n => ⟨n+1,Nat.lt_succ_self _⟩⟩
  simpa using saturated_step (cap:=1) (income:=1) (cost:=1) (by norm_num) le_rfl le_rfl

theorem recharge_cycle :
    ∃ s f p : ℕ → ℝ, Admissible 1 s f p ∧ (∀ t, s t ≠ s (t+1)) ∧
      (∀ t, s (t+2) = s t) := by
  let s := fun t : ℕ => if t%2 = 0 then (0:ℝ) else 1
  refine ⟨s, fun _ => 1, s, ⟨by simp [s],fun t => ?_⟩,?_,?_⟩
  · rcases Nat.mod_two_eq_zero_or_one t with even|odd
    · simp [available,s,even,show (t+1)%2 = 1 by omega]
    · norm_num [available,s,odd,show (t+1)%2 = 0 by omega]
  · intro t
    unfold s
    split_ifs <;> first | omega | norm_num
  · intro t
    simp [s]

/-- A lifetime slot belongs to a founder, never to its descendants.
Recycling the slot after retirement would violate injectivity. -/
theorem founder_limit {born founders slots : ℕ}
    (assign : Fin born → Fin founders × Fin slots) (unique : Function.Injective assign) :
    born ≤ founders * slots := by
  simpa using Fintype.card_le_of_injective assign unique

theorem combined_birth_limit {born founders slots : ℕ}
    (assign : Fin born → Fin founders × Fin slots) (unique : Function.Injective assign)
    (run : Admissible cap stock inflow paid) (cost : ℝ) (pos : 0 < cost) (n : ℕ)
    (covered : born * cost ≤ ∑ t ∈ Finset.range n, paid t) :
    (born:ℝ) ≤ min ((founders:ℝ)*slots) ((stock 0 + ∑ t ∈ Finset.range n, inflow t) / cost) := by
  exact le_min (by exact_mod_cast founder_limit assign unique)
    ((le_div_iff₀ pos).mpr (covered.trans (spending_limit run n)))

end Research.AESM.EnergeticStability
