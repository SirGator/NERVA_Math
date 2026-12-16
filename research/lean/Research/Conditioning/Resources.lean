module

public import Research.Conditioning.Regions
public import Research.AESM.EnergeticStability

@[expose] public section

/-! LR-0087. Optional accounting with per-interval maintenance,
incoming-contact cost and activation cost in common units. A scalar
supply model is not a physiological claim or a control law. -/
namespace Research.Conditioning.Resources
open Regions Scaling.RegionalMass AESM.ResourceDynamics Finset

noncomputable section

def cost (m c a cells contacts active : ℝ) := m*cells + c*contacts + a*active

theorem total {R V E : Type*} [Fintype R] [Fintype V] [Fintype E]
    (p : Partition R V) (dst : E → V) (active : V → ℝ) (m c a : ℝ) :
    ∑ i, cost m c a (cells p i) (incoming p dst i) (mass p i active) =
      cost m c a (Fintype.card V) (Fintype.card E) (∑ v, active v) := by
  simp only [cost,cells,sum_add_distrib,← mul_sum,vertex_total,incoming_total,partition_total]

theorem maximum_activity {m c a population edges active available : ℝ}
    (unit : 0 < a) :
    cost m c a population edges active ≤ available ↔
      active ≤ (available - m*population - c*edges)/a := by
  rw [le_div_iff₀ unit]
  unfold cost
  constructor <;> intro h <;> linarith

theorem standing_cost {m c a population edges active budget : ℝ}
    (variableCost : 0 ≤ a*active) (high : budget < m*population + c*edges) :
    ¬ cost m c a population edges active ≤ budget := by
  unfold cost
  linarith

theorem volume_budget (m c a v density degree rate budget : ℝ) :
    cost m c a (v*density) (degree*(v*density)) (rate*(v*density)) ≤ budget ↔
      v*density*(m + c*degree + a*rate) ≤ budget := by
  unfold cost
  ring_nf

theorem activity_horizon {cap : ℝ} {stock supply paid : ℕ → ℝ}
    (run : Admissible cap stock supply paid) {m c a population edges : ℝ}
    (unit : 0 < a) (active : ℕ → ℝ) (n : ℕ)
    (charged : ∀ i < n, cost m c a population edges (active i) ≤ paid i) :
    ∑ i ∈ range n, active i ≤
      (stock 0 + (∑ i ∈ range n, supply i) - n*(m*population+c*edges)) / a := by
  have h := (sum_le_sum (s := range n)
    (fun i hi => charged i (mem_range.mp hi))).trans (spending_limit run n)
  simp only [cost,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at h
  rw [le_div_iff₀ unit]
  linarith

theorem sustainable {cap supply m c a population edges active : ℝ}
    (funded : cost m c a population edges active ≤ cap)
    (renewed : cost m c a population edges active ≤ supply)
    (legal : 0 ≤ cost m c a population edges active) :
    ∃ stock, Admissible cap stock (fun _ => supply)
      (fun _ => cost m c a population edges active) :=
  ⟨_, AESM.EnergeticStability.saturated_step legal funded renewed⟩

theorem density_cost :
    cost 1 1 1 10 20 5 = 35 ∧ cost 1 1 1 20 40 10 = 70 ∧
    cost 1 1 1 20 80 10 = 110 := by norm_num [cost]

end
end Research.Conditioning.Resources
