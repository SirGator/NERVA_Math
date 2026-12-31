import Mathlib

/-! A single simultaneous input to passive threshold cells. Each cell has
the same number of contacts. Inputs and pre-event distances to threshold
are held fixed when the weights change. No recurrence or delayed feedback. -/
namespace Research.VisualBudget
noncomputable section

variable {n d : ℕ}

def mean (w : Fin d → ℝ) : ℝ := (∑ j, w j) / d
def drive (w x : Fin d → ℝ) : ℝ := ∑ j, w j * x j
def budget (w : Fin n → Fin d → ℝ) : ℝ := ∑ i, ∑ j, w i j
def localMean (w : Fin n → Fin d → ℝ) (i : Fin n) : Fin d → ℝ := fun _ => mean (w i)
def globalMean (w : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun _ _ => mean (fun i => mean (w i))

theorem sum_mean (hd : 0 < d) (w : Fin d → ℝ) :
    (∑ _ : Fin d, mean w) = ∑ j, w j := by
  simp only [mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (d : ℝ) ≠ 0 := by positivity
  field_simp

theorem same_budget (hn : 0 < n) (hd : 0 < d) (w : Fin n → Fin d → ℝ) :
    budget (localMean w) = budget w ∧ budget (globalMean w) = budget w := by
  have localEq : budget (localMean w) = budget w := by
    unfold budget localMean
    exact Finset.sum_congr rfl fun i _ => sum_mean hd (w i)
  refine ⟨localEq, ?_⟩
  rw [← localEq]
  unfold budget globalMean localMean
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i (_ : Fin d) => mean (w i))]
  exact Finset.sum_congr rfl fun _ _ => sum_mean hn (fun i => mean (w i))

theorem flat_drive (m : ℝ) (x : Fin d → ℝ) :
    drive (fun _ => m) x = m * ∑ j, x j := by
  simp only [drive, Finset.mul_sum]

/-- A common upper bound on the incident signal, a lower bound on
threshold distances, and one cell with enough locally retained weight. -/
theorem silent_vs_active (w x : Fin n → Fin d → ℝ) (gap : Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) {S D : ℝ}
    (upper : ∀ i, ∑ j, x i j ≤ S) (lower : ∀ i, D ≤ gap i)
    (quiet : mean (fun i => mean (w i)) * S < D)
    (t : Fin n) (cross : gap t ≤ mean (w t) * ∑ j, x t j) :
    (∀ i, drive (globalMean w i) (x i) < gap i) ∧
      gap t ≤ drive (localMean w t) (x t) := by
  have hp : 0 ≤ mean (fun i => mean (w i)) := by
    unfold mean
    exact div_nonneg (Finset.sum_nonneg fun i _ =>
      div_nonneg (Finset.sum_nonneg fun j _ => hw i j) (by positivity)) (by positivity)
  constructor
  · intro i
    unfold globalMean
    rw [flat_drive]
    exact (mul_le_mul_of_nonneg_left (upper i) hp).trans_lt (quiet.trans_le (lower i))
  · unfold localMean
    rw [flat_drive]
    exact cross

/-- Only variation in the incident signals within a target can change
its drive under local averaging. The reference level c can be arbitrary. -/
theorem centered_error (hd : 0 < d) (w x : Fin d → ℝ) (c : ℝ) :
    drive w x - mean w * ∑ j, x j = ∑ j, (w j - mean w) * (x j - c) := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    drive, sum_mean hd w, sub_self, sub_zero]

/-- The input level may differ between cells. Within one target, a
constant signal makes the local average exact for that event. -/
theorem constant_input (hd : 0 < d) (w : Fin d → ℝ) (c : ℝ) :
    drive w (fun _ => c) = drive (fun _ : Fin d => mean w) (fun _ => c) := by
  rw [flat_drive]
  apply sub_eq_zero.mp
  rw [centered_error hd w _ c]
  simp

/-- Uniformly close weights bound the drive error for nonnegative inputs. -/
theorem drive_error (w x : Fin d → ℝ) {ε : ℝ} (hx : ∀ j, 0 ≤ x j)
    (near : ∀ j, |w j - mean w| ≤ ε) :
    |drive w x - mean w * ∑ j, x j| ≤ ε * ∑ j, x j := by
  rw [drive, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (hx j)]
  exact mul_le_mul_of_nonneg_right (near j) (hx j)

/-- A cell cannot switch sides if the averaged drive has more margin
than the worst-case error. Equality at the threshold counts as firing. -/
theorem stable_threshold (w x : Fin d → ℝ) {ε gap : ℝ} (hx : ∀ j, 0 ≤ x j)
    (near : ∀ j, |w j - mean w| ≤ ε)
    (margin : ε * ∑ j, x j < |mean w * ∑ j, x j - gap|) :
    gap ≤ drive w x ↔ gap ≤ mean w * ∑ j, x j := by
  obtain ⟨hl,hu⟩ := abs_le.mp (drive_error w x hx near)
  rcases le_total gap (mean w * ∑ j, x j) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at margin
    exact iff_of_true (by linarith) h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at margin
    have nonneg := (abs_nonneg _).trans (drive_error w x hx near)
    exact iff_of_false (by linarith) (by linarith)

/-- Same four positive weights and unit input at every contact.
Only the first cell crosses 1.5 with local means, neither with global. -/
theorem example_two_cells :
    let w : Fin 2 → Fin 2 → ℝ := ![![1, 0.8], ![0.1, 0.1]]
    let x : Fin 2 → ℝ := fun _ => 1
    budget w = 2 ∧ budget (localMean w) = 2 ∧ budget (globalMean w) = 2 ∧
      drive (localMean w 0) x = 1.8 ∧ drive (localMean w 1) x = 0.2 ∧
      drive (globalMean w 0) x = 1 ∧ drive (globalMean w 1) x = 1 := by
  norm_num [budget, drive, localMean, globalMean, mean, Fin.sum_univ_two]

end
end Research.VisualBudget
