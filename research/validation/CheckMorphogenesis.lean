import Research.Tissue

/-! LR-0072. Parameters of the developmental assay. The observation
windows, delays and supplies are hypotheses, not facts about Rust. -/
open Research.Tissue

example (a b : List ℕ) (ha : a.length = 56) (hb : b.length = 56) :
    GrowthBudget.spent 10 5 10 a + GrowthBudget.spent 2 1 2 b ≤ 342 := by
  have x := GrowthBudget.horizon_bound 10 5 10 a
  have y := GrowthBudget.horizon_bound 2 1 2 b
  rw [ha] at x
  rw [hb] at y
  omega

example (ds : List ℕ) (h : ds.length = 56) :
    GrowthBudget.spent 2 1 2 ds ≤ 57 := by
  have bound := GrowthBudget.horizon_bound 2 1 2 ds
  rw [h] at bound
  omega

example {i j k : ℝ} (hi : |i| ≤ 3.5) (hj : |j| ≤ 3.5) (hk : |k| ≤ 3.5) :
    1 ≤ max 0 (1 - ((i+3)^2 + j^2 + k^2)/100) +
        max 0 (1 - ((i-3)^2 + j^2 + k^2)/100) :=
  DevelopmentField.cube_coverage (by linarith) (by linarith) (by linarith)

example (hops : ℕ) (path : 0 < hops) (arrival : 1100 + hops * 1000 ≤ 2100) :
    hops = 1 :=
  EffectOnset.one_hop (delay := 1000) (elapsed := 1000) (by decide)
    path (by omega) (by decide)

example (edges : ℕ → ℕ → Prop) (n : ℕ) (born : 512 ≤ n)
    (fresh : ∀ i j, 512 ≤ i → j < 512 → ¬ edges i j) :
    ¬ ReturnPath.reaches edges {x | x < 512} n :=
  ReturnPath.no_return edges _ (not_lt.mpr born)
    (fun i j hi hj => fresh i j (le_of_not_gt hi) hj)
