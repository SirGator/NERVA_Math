module

public import Mathlib

@[expose] public section

/-! LR-0074 · NSCRD. Fractional census of vertices and weighted edge incidences in a directed multigraph. -/
namespace Research.Scaling.RegionalMass

variable {R V E : Type*} [Fintype R] [Fintype V] [Fintype E]
structure Partition (R V : Type*) [Fintype R] where
  w : R → V → ℝ
  unit : ∀ i v, w i v ∈ Set.Icc (0:ℝ) 1
  norm : ∀ v, ∑ i, w i v = 1

variable (p : Partition R V)
noncomputable def mass (i : R) (a : V → ℝ) := ∑ v, p.w i v * a v
noncomputable def flow (src dst : E → V) (a : E → ℝ) (i j : R) :=
  ∑ e, p.w i (src e) * p.w j (dst e) * a e

theorem partition_total (a : V → ℝ) : ∑ i, mass p i a = ∑ v, a v := by
  unfold mass
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, p.norm]

theorem vertex_total : ∑ i, mass p i (fun _ => 1) = Fintype.card V := by
  simp [partition_total]

omit [Fintype V] in
theorem flow_total (src dst : E → V) (a : E → ℝ) :
    ∑ i, ∑ j, flow p src dst a i j = ∑ e, a e := by
  unfold flow
  have h (i : R) : ∑ j, ∑ e, p.w i (src e) * p.w j (dst e) * a e =
      ∑ e, p.w i (src e) * a e := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, ← Finset.mul_sum, p.norm]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, p.norm]

omit [Fintype V] in
theorem edge_total (src dst : E → V) :
    ∑ i, ∑ j, flow p src dst (fun _ => 1) i j = Fintype.card E := by
  simp [flow_total]

end Research.Scaling.RegionalMass
