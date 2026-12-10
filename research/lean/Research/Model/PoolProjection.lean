import NERVA.Learning.Competition

/-! # Gesättigte Projektion eines lokalen Synapsenpools -/

open scoped BigOperators

namespace Research.PoolProjection

noncomputable section

variable {I : Type*} [Fintype I]

def positive (w : I → ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => 0 < w i

def budget (w : I → ℝ) (requested : ℝ) : ℝ :=
  NERVA.effectiveBudget requested (positive w).card

private def saturationScale (w : I → ℝ) : ℝ :=
  ∑ i ∈ positive w, 2 / w i

private theorem mem_positive (w : I → ℝ) (i : I) : i ∈ positive w ↔ 0 < w i := by
  classical
  simp [positive]

private theorem saturationScale_nonneg (w : I → ℝ) : 0 ≤ saturationScale w := by
  exact Finset.sum_nonneg fun i hi => div_nonneg (by norm_num) ((mem_positive w i).mp hi).le

private theorem sum_at_saturation (w : I → ℝ) :
    (∑ i, NERVA.projectWeight (w i) (saturationScale w)) = 2 * (positive w).card := by
  classical
  calc
    _ = ∑ i, if i ∈ positive w then (2 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ positive w
      · have hp := (mem_positive w i).mp hi
        have hscale : 2 / w i ≤ saturationScale w :=
          Finset.single_le_sum (fun j hj => div_nonneg (by norm_num)
            ((mem_positive w j).mp hj).le) hi
        have hcap : 2 ≤ w i * saturationScale w := by
          simpa [mul_comm] using (div_le_iff₀ hp).mp hscale
        simp [hi, NERVA.projectWeight, not_le.mpr hp, min_eq_left hcap]
      · have hw : w i ≤ 0 := le_of_not_gt (fun hp => hi ((mem_positive w i).mpr hp))
        simp [hi, NERVA.projectWeight, hw]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [mul_comm]

private theorem projection_sum_continuous (w : I → ℝ) :
    Continuous (fun scale : ℝ => ∑ i, NERVA.projectWeight (w i) scale) := by
  apply continuous_finsetSum
  intro i _
  change Continuous (fun scale : ℝ => if w i ≤ 0 then 0 else min 2 (w i * scale))
  by_cases hi : w i ≤ 0
  · simpa only [ite_eq_left hi] using
      (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  · simp only [ite_eq_right hi]
    exact continuous_const.min (continuous_const.mul continuous_id)

/-- Zu jedem nichtnegativen Budget gibt es eine gemeinsame Skalierung mit
exakter Budgeterhaltung und Kappung bei `2` pro Synapse. -/
theorem exists_projecting_scale (w : I → ℝ) {requested : ℝ} (h : 0 ≤ requested) :
    ∃ scale : ℝ, 0 ≤ scale ∧ (∑ i, NERVA.projectWeight (w i) scale) = budget w requested := by
  let total (a : ℝ) := ∑ i, NERVA.projectWeight (w i) a
  have hzero : total 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : w i ≤ 0 <;> simp [NERVA.projectWeight, hi]
  have hcap : total (saturationScale w) = 2 * (positive w).card := sum_at_saturation w
  have hmem : budget w requested ∈ Set.Icc (total 0) (total (saturationScale w)) := by
    rw [hzero, hcap]
    exact ⟨le_min h (by positivity), min_le_right _ _⟩
  obtain ⟨a, ha, heq⟩ := intermediate_value_Icc (saturationScale_nonneg w)
    (projection_sum_continuous w).continuousOn hmem
  exact ⟨a, ha.1, heq⟩

/-- Reelles Modell der gesättigten Konkurrenzprojektion des lokalen Zielneurons. -/
def normalize (w : I → ℝ) (requested : ℝ) (h : 0 ≤ requested) : I → ℝ :=
  fun i => NERVA.projectWeight (w i) (Classical.choose (exists_projecting_scale w h))

theorem normalize_sum (w : I → ℝ) (requested : ℝ) (h : 0 ≤ requested) :
    (∑ i, normalize w requested h i) = budget w requested :=
  (Classical.choose_spec (exists_projecting_scale w h)).2

theorem normalize_mem (w : I → ℝ) (requested : ℝ) (h : 0 ≤ requested) (i : I) :
    normalize w requested h i ∈ Set.Icc 0 2 := by
  let a := Classical.choose (exists_projecting_scale w h)
  have ha : 0 ≤ a := (Classical.choose_spec (exists_projecting_scale w h)).1
  change NERVA.projectWeight (w i) a ∈ Set.Icc 0 2
  refine ⟨?_, NERVA.projectWeight_le_two _ _⟩
  by_cases hi : w i ≤ 0
  · simp [NERVA.projectWeight, hi]
  · simpa only [NERVA.projectWeight, ite_eq_right hi] using
      le_min (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (le_of_not_ge hi) ha)

theorem normalize_zero (w : I → ℝ) (requested : ℝ) (h : 0 ≤ requested) {i : I}
    (hi : w i = 0) : normalize w requested h i = 0 := by
  simp [normalize, hi, NERVA.projectWeight_zero]

private theorem monotone_projectWeight (w : ℝ) : Monotone (NERVA.projectWeight w) := by
  intro a b hab
  by_cases hw : w ≤ 0
  · simp [NERVA.projectWeight, hw]
  · simp only [NERVA.projectWeight, ite_eq_right hw]
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left hab (le_of_not_ge hw))

/-- Die Gewichtsverteilung ist eindeutig, selbst wenn die Skalierung nach der
vollständigen Sättigung mehrere Lösungen hat. -/
theorem normalize_eq_of_sum (w : I → ℝ) (requested : ℝ) (h : 0 ≤ requested)
    (a : ℝ) (hs : (∑ i, NERVA.projectWeight (w i) a) = budget w requested) :
    normalize w requested h = fun i => NERVA.projectWeight (w i) a := by
  classical
  let b := Classical.choose (exists_projecting_scale w h)
  change (fun i => NERVA.projectWeight (w i) b) = _
  have ht := normalize_sum w requested h
  change (∑ i, NERVA.projectWeight (w i) b) = _ at ht
  funext i
  rcases le_total b a with hab | hba
  · apply le_antisymm (monotone_projectWeight (w i) hab)
    by_contra! hlt
    have hsum := Finset.sum_lt_sum (fun j _ => monotone_projectWeight (w j) hab)
      ⟨i, Finset.mem_univ _, hlt⟩
    rw [ht, hs] at hsum
    exact (lt_irrefl _ hsum)
  · refine le_antisymm ?_ (monotone_projectWeight (w i) hba)
    by_contra! hlt
    have hsum := Finset.sum_lt_sum (fun j _ => monotone_projectWeight (w j) hba)
      ⟨i, Finset.mem_univ _, hlt⟩
    rw [ht, hs] at hsum
    exact (lt_irrefl _ hsum)

/-- Zwei eingehende Synapsen ohne vorgegebene Bedeutung ihrer Indizes. -/
def pairWeights (a b : ℝ) : Bool → ℝ := fun i => if i then a else b

private theorem pair_second (a b requested : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : 0 ≤ requested) (hcap : requested ≤ 2) :
    normalize (pairWeights a b) requested h false = b * (requested / (a + b)) := by
  classical
  let w := pairWeights a b
  let scale := requested / (a + b)
  have hsum : 0 < a + b := add_pos ha hb
  have hs : 0 ≤ scale := div_nonneg h hsum.le
  have hpositive : positive w = Finset.univ := by
    ext i
    rw [mem_positive]
    cases i <;> simp [w, pairWeights, ha, hb]
  have hbudget : budget w requested = requested := by
    rw [budget, hpositive, NERVA.effectiveBudget, min_eq_left]
    exact hcap.trans (by norm_num)
  have hpoint (i : Bool) : NERVA.projectWeight (w i) scale = w i * scale := by
    have hw : 0 < w i := by cases i <;> simp [w, pairWeights, ha, hb]
    have hbound : w i ≤ a + b := by cases i <;> simp [w, pairWeights, ha.le, hb.le]
    have hscale : (a + b) * scale = requested := by
      dsimp [scale]
      field_simp
    have hsmall : w i * scale ≤ 2 := by
      calc
        _ ≤ (a + b) * scale := mul_le_mul_of_nonneg_right hbound hs
        _ = requested := hscale
        _ ≤ 2 := hcap
    simp [NERVA.projectWeight, not_le.mpr hw, min_eq_right hsmall]
  have htotal : (∑ i, NERVA.projectWeight (w i) scale) = budget w requested := by
    simp_rw [hpoint]
    rw [← Finset.sum_mul, Fintype.sum_bool, hbudget]
    change (a + b) * scale = requested
    dsimp [scale]
    field_simp <;> ring
  change normalize w requested h false = _
  rw [normalize_eq_of_sum w requested h scale htotal]
  exact hpoint false

/-- Verstärkung der ersten Synapse schwächt die zweite durch das gemeinsame
Budget, auch wenn am zweiten Gewicht vor der Projektion nichts geändert wurde. -/
theorem competition_weakens_other_synapse {a a' b requested : ℝ} (ha : 0 < a)
    (hup : a < a') (hb : 0 < b) (h : 0 < requested) (hcap : requested ≤ 2) :
    normalize (pairWeights a' b) requested h.le false <
      normalize (pairWeights a b) requested h.le false := by
  rw [pair_second a' b requested (ha.trans hup) hb h.le hcap,
    pair_second a b requested ha hb h.le hcap]
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_left h (add_pos ha hb) (by linarith : a + b < a' + b)) hb

end
end Research.PoolProjection
