import Research.Temporal

/-! LR-0075. Integer microseconds relative to the copy pulse. -/
open Research.Temporal Access Integration Plasticity Acquisition

example : (1400-1)/1000 = 1 ∧ (3400-1)/1000 = 3 ∧ (6400-1)/1000 = 6 := by decide
example : (2000-1)/1000 = 1 := by decide
example (h : ℕ) : 0 < h ∧ earlyPair (h*1000) 1400 3500 ↔ h = 1 := by
  unfold earlyPair
  omega
example (h : ℕ) : 0 < h ∧ earlyPair (h*1000) 3400 3500 ↔ 1 ≤ h ∧ h ≤ 3 := by
  unfold earlyPair
  omega
example (h : ℕ) : 0 < h ∧ earlyPair (h*1000) 6400 3500 ↔ 3 ≤ h ∧ h ≤ 6 := by unfold earlyPair; omega
example : ¬ earlyPair 1000 4500 3500 ∧ ¬ earlyPair 1400 1400 3500 := by unfold earlyPair; omega
example : ¬ ∃ h : ℕ, 0 < h ∧ earlyPair (h*1000) 2000 1000 := by
  rw [possible_depth (by decide)]
  decide
example {t : ℕ} (ht : 1000 ≤ t) : 6400 < t+6000 := image_blocked ht (by decide)
example : ¬ (7000 < 1000+6000) := by decide

example (f : Fin 2 → ℝ) (limited : ∀ i, f i ≤ 0.43) : (∑ i, f i) < 1 := by
  by_contra! h
  have bound := coincidence_floor f (residual:=0) limited (show 1 ≤ 0 + ∑ i, f i by simpa only [zero_add] using h)
  norm_num at bound
example (w : ℕ → ℝ) (start : w 0 = 0.43) (step : ∀ i, w (i+1) ≤ w i + 0.005) :
    2*w 13 < 1 := by
  have h := accumulation w 0.005 step 13
  norm_num at h
  linarith
example : 1 ≤ addPair 0.998 1 0.0045 4000 4200 3500 := by
  rw [new_crossing (by norm_num)]
  unfold earlyPair
  norm_num
example : addPair 0.998 1 0.0045 4000 7500 3500 = 0.998 := by norm_num [addPair]
example : 1 ≤ potential (2*0.455) 0.2 200 4000 := background_assist (by norm_num)
example : 1 ≤ potential 0.5 0.5 0 4000 ∧ potential 0.5 0.5 4000 4000 < 1 :=
  internal_selectivity (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : retentionRate ({1,2} : Finset ℕ) {2} {1,2} = none := by decide
example : retentionRate ({1,2} : Finset ℕ) {1,3,4} {1,2,4} = some (1/2) := by
  have na : (acquired ({1,2} : Finset ℕ) {1,3,4}).card = 2 := by decide
  have nk : (kept ({1,2} : Finset ℕ) {1,3,4} {1,2,4}).card = 1 := by decide
  norm_num [retentionRate,na,nk]
example : kept ({1} : Finset ℕ) {1,2} {1,3} = ∅ := by decide
