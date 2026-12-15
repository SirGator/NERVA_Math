import Research.Perception

/-! LR-0073. Parameter checks, conditional on the mathematical hypotheses. -/
open Research.Perception

example (x : ℕ → (Fin 1280 × Fin 800 × Fin 3) → ℤ) (n : ℕ) (i) :
    x 0 i + ∑ t ∈ Finset.range n, InformationPreservation.events x t i = x n i :=
  InformationPreservation.recover x n i

example (w : ℝ) (hw : 0 < w) :
    1 < InhibitoryDynamics.gain w (4/5) (1/4) := by
  rw [InhibitoryDynamics.amplifies_iff hw (by norm_num)]
  norm_num

example (w : ℝ) (hw : 0 < w) :
    ¬ 1 < InhibitoryDynamics.gain w 1 1 := by
  rw [InhibitoryDynamics.amplifies_iff hw (by norm_num)]
  norm_num

example (a b c d x : ℝ) :
    ReceptiveFieldDevelopment.transmitted [a,b,c,d] x = x :=
  ReceptiveFieldDevelopment.split_conserves _ _

example (f p : ℝ) (hf : f ∈ Set.Icc (1/2:ℝ) (3/2)) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    ReceptiveFieldDevelopment.update f (9/100*p) (3/2) ∈ Set.Icc (1/2:ℝ) (3/2) := by
  apply ReceptiveFieldDevelopment.contact_bound hf
  · constructor <;> linarith [hp.1, hp.2]
  · constructor <;> norm_num

example (p : ℝ × ℝ) :
    (MemoryConsolidationDynamics.sleep 3 p).1 - (MemoryConsolidationDynamics.sleep 3 p).2 =
      (105/128)^3 * (p.1 - p.2) :=
  MemoryConsolidationDynamics.repeated_gap 3 p

example (x : ℕ → ℝ) (h : x 0 < 1) (step : ∀ n, x (n+1) = 3/4 * x n + 1/4) :
    ¬ ∃ n, 1 ≤ x n := by
  rw [SpontaneousReactivation.eventual_crossing h (by norm_num) (by norm_num) step]
  norm_num

example (x y : Finset (Fin 32)) (h : x.card = 24) (k : y.card = 18) :
    10 ≤ (x ∩ y).card := by
  have b := ContinualGeneralization.retained_sharp x y Finset.univ
    (Finset.subset_univ _) (Finset.subset_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at b
  omega
