module

public import Research.ActionChoice.Pilot
public import Research.LinkStudy.Coincidence

@[expose] public section

/-! LR-0086. A restricted first-hop assay. At most one impulse per
inner contact contributes. Direct visual input, motor copies and prior
charge must be excluded or bounded separately at the observed target. -/
namespace Research.ActionChoice.Relay
open LinkStudy.Coincidence LinkStudy.Degree Finset

theorem three_contacts {m degree : ℕ} {a age : Fin m → ℝ} {τ r θ : ℝ}
    (positive : 0 < τ) (earlier : ∀ i, 0 ≤ age i)
    (weights : ∀ i, a i ≤ 0.44) (distinct : m ≤ degree)
    (background : r < 0.12) (threshold : 1 ≤ θ)
    (reaches : θ ≤ sumAt a age τ r) : 3 ≤ degree := by
  have count := limited positive (by norm_num) earlier weights reaches
  by_contra! h
  have : (m:ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
  linarith

theorem residual_boundary :
    1 ≤ sumAt (fun _ : Fin 2 => 0.44) (fun _ => 0) 4000 0.12 := by
  norm_num [sumAt,Fin.sum_univ_succ]

theorem three_insufficient :
    sumAt (fun _ : Fin 3 => 0.3) (fun _ => 0) 4000 0 < 1 := by
  norm_num [sumAt,Fin.sum_univ_succ]

theorem response_cap {b : ℕ} (p : Parents b) (active : Finset (Fin b))
    (eligible : ∀ j ∈ active, 3 ≤ (p j).card) : 3*active.card ≤ count p := by
  have sub : ∑ i ∈ active, (p i).card ≤ count p :=
    sum_le_sum_of_subset (subset_univ _)
  have := sum_le_sum eligible
  simpa [mul_comm] using this.trans sub

theorem balanced_silence {b : ℕ} (p : Parents b) (active : Finset (Fin b))
    (eligible : ∀ j ∈ active, 3 ≤ (p j).card)
    (low : ∀ j, (p j).card ≤ 2) : active = ∅ := by
  ext j
  simp only [notMem_empty,iff_false]
  exact fun h => (by omega : ¬ 3 ≤ 2) ((eligible j h).trans (low j))

end Research.ActionChoice.Relay
