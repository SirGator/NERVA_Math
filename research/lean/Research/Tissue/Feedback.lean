import Research.Tissue.Stability

/-! A feedback path survives exactly when it avoids the cut. In a branching
network, attenuation along every individual path can still coexist with
growth of the combined activity. -/
namespace Research.Tissue

theorem path_survives_cut_iff {Edge : Type*} [DecidableEq Edge]
    {path edges cut : Finset Edge} (present : path ⊆ edges) :
    path ⊆ edges \ cut ↔ Disjoint path cut := by
  constructor
  · intro retained
    exact Finset.disjoint_left.mpr fun _ inPath inCut =>
      (Finset.mem_sdiff.mp (retained inPath)).2 inCut
  · intro avoids edge inPath
    exact Finset.mem_sdiff.mpr ⟨present inPath, Finset.disjoint_left.mp avoids inPath⟩

noncomputable def branchingCoupling : Coupling (Fin 3) := fun i j => if i = j then 0 else 3 / 5

/-- Every closed walk using only existing edges has this same per-step
attenuation, even if a walk repeats vertices. -/
theorem branching_walk_attenuates (edges : List (Fin 3 × Fin 3))
    (valid : ∀ e ∈ edges, e.1 ≠ e.2) (nonempty : edges ≠ []) :
    (edges.map fun e => branchingCoupling e.2 e.1).prod < 1 := by
  have gain : (edges.map fun e => branchingCoupling e.2 e.1).prod =
      (3 / 5 : ℝ) ^ edges.length := by
    clear nonempty
    induction edges with
    | nil => simp
    | cons edge rest ih =>
        have different := valid edge (by simp)
        have tail : ∀ e ∈ rest, e.1 ≠ e.2 := fun e he => valid e (by simp [he])
        rw [List.map_cons, List.prod_cons, ih tail, List.length_cons, pow_succ]
        simp [branchingCoupling, Ne.symm different, mul_comm]
  rw [gain]
  exact pow_lt_one₀ (by norm_num) (by norm_num)
    (by simpa [List.length_eq_zero_iff] using nonempty)

theorem branching_uniform_step (level : ℝ) (i : Fin 3) :
    response branchingCoupling (fun _ => level) i = (6 / 5) * level := by
  fin_cases i <;> norm_num [response, branchingCoupling, Fin.sum_univ_succ] <;> ring

/-- Branching adds two attenuated contributions per step. Thus checking
each closed walk separately gives no uniform contraction certificate. -/
theorem branching_uniform_growth (n : ℕ) (i : Fin 3) :
    unforced (fun _ => branchingCoupling) (fun _ => 1) n i = (6 / 5 : ℝ) ^ n := by
  induction n generalizing i with
  | zero => simp [unforced]
  | succ n ih =>
      rw [unforced, show unforced (fun _ => branchingCoupling) (fun _ => 1) n =
        fun _ => (6 / 5 : ℝ) ^ n from funext ih, branching_uniform_step, pow_succ, mul_comm]

end Research.Tissue
