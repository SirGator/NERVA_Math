module

public import Mathlib
public import Research.Scaling.Coverage

@[expose] public section

/-! LR-0076. Degree, edge density and direct access have different units. -/
namespace Research.Allometry.Wiring

open Research.Scaling.Coverage

theorem exact_degree {n s d : ℕ} (target : Fin s → Fin n)
    (regular : ∀ i, degree target i = d) : s = n*d := by
  simpa [regular] using (counted target).symm

/-- A directed no-loop density is normalized by n(n-1), rather than n². -/
theorem edge_fraction {n s d : ℕ} (target : Fin s → Fin n) (regular : ∀ i, degree target i = d)
    (many : 1 < n) :
    (s:ℝ)/(n*(n-1:ℝ)) = d/(n-1:ℝ) := by
  rw [exact_degree target regular]
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  push_cast
  field_simp

/-- Uniform incidence in an ensemble. m is the number of active sources
among a target's n possible predecessors, each represented exactly r times. -/
theorem uniform_access {n d m r runs : ℕ} (balanced : n*r = runs*d)
    (many : 0 < n) (trials : 0 < runs) :
    (m:ℝ)*r/runs = m*d/(n:ℝ) := by
  have h : (n:ℝ)*r = runs*(d:ℝ) := by exact_mod_cast balanced
  field_simp
  nlinarith [congrArg (fun x : ℝ => m*x) h]

theorem dilution {n n' d m : ℝ} (pos : 0 < n) (grow : n < n')
    (degreePos : 0 < d) (active : 0 < m) : m*d/n' < m*d/n :=
  div_lt_div_of_pos_left (mul_pos active degreePos) pos grow

/-- A fixed fraction of possible predecessors exactly offsets dilution in
the balanced model. -/
theorem proportional_degree {n d m k : ℝ} (scale : 0 < k) :
    m*(k*d)/(k*n) = m*d/n := by
  rw [← mul_assoc, mul_comm m k, mul_assoc]
  exact mul_div_mul_left _ _ scale.ne'

theorem fewer_dense_targets {I : Type*} [Fintype I] (contacts : I → ℕ) (threshold cap : ℕ)
    (limited : ∑ i, contacts i ≤ cap) :
    (Finset.univ.filter (fun i => threshold ≤ contacts i)).card * threshold ≤ cap := by
  let chosen := Finset.univ.filter (fun i => threshold ≤ contacts i)
  calc
    _ = ∑ _i ∈ chosen, threshold := by simp [chosen]
    _ ≤ ∑ i ∈ chosen, contacts i := Finset.sum_le_sum fun _ mem => (Finset.mem_filter.mp mem).2
    _ ≤ ∑ i, contacts i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ cap := limited

end Research.Allometry.Wiring
