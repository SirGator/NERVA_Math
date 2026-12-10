import NERVA.Learning.Improvements
import Research.Model.RecruitedProtection
import Research.Model.SoftLanding

/-! # Erhalt positiver Afferenzen unter synapsenlokaler Depression

Die folgenden Sätze modellieren die reelle Gewichtsaktualisierung ohne
anschließende Änderung durch Gewichtswettbewerb oder strukturelle Entfernung.
Die Anwendungsgrenzen für native `f32`-Gewichte stehen in LR-0021.
-/

namespace Research.RecruitedRegulation

open NERVA

noncomputable section

def depressionPressure (updates : List ℝ) : ℝ :=
  (updates.map fun delta => max 0 (-delta)).sum

private theorem depress_step_le (room magnitude : ℝ) (hroom : 0 < room) :
    softStepUp room magnitude ≤ magnitude := by
  unfold softStepUp
  have he := Real.add_one_le_exp (-(magnitude / room))
  calc
    _ ≤ room * (magnitude / room) := mul_le_mul_of_nonneg_left (by linarith) hroom.le
    _ = _ := by field_simp

/-- Der realisierte Verlust eines reellen Schritts ist höchstens der
angeforderte depressive Lerndruck. -/
theorem soft_update_loss_bound (b : WeightBounds) (w delta : ℝ)
    (hw : b.min ≤ w ∧ w ≤ b.max) :
    w - max 0 (-delta) ≤ softUpdate b w delta := by
  by_cases hd : 0 ≤ delta
  · rw [max_eq_left (neg_nonpos.mpr hd), sub_zero]
    by_cases h : w < b.max
    · rw [Tam.softUpdate_up b w delta hd h]
      exact le_add_of_nonneg_right (softStepUp_nonneg (sub_pos.mpr h) hd)
    · simp [softUpdate, hd, show b.max - w ≤ 0 by linarith, hw.2]
  · rw [max_eq_right (by linarith : 0 ≤ -delta)]
    by_cases h : b.min < w
    · rw [Tam.softUpdate_down b w delta (lt_of_not_ge hd) h]
      exact sub_le_sub_left (depress_step_le _ _ (sub_pos.mpr h)) _
    · simp only [softUpdate, ite_eq_right hd, ite_eq_left (show w - b.min ≤ 0 by linarith)]
      linarith

/-- Der verbleibende Abstand kann direkt berechnet werden. Diese Form
vermeidet die Subtraktion zweier nahezu gleicher Gewichte. -/
theorem soft_update_down_residue (b : WeightBounds) (w delta : ℝ)
    (hw : b.min < w) (hd : delta < 0) :
    softUpdate b w delta = b.min + (w - b.min) * Real.exp (delta / (w - b.min)) := by
  rw [Tam.softUpdate_down b w delta hd hw]
  unfold softStepUp
  rw [neg_div, neg_neg]
  ring

/-- Ein reeller Schritt erreicht die untere Schranke aus dem Inneren
bei endlichem Lerndruck nicht. -/
theorem soft_update_above_min (b : WeightBounds) (w delta : ℝ)
    (hw : b.min < w) (hmax : w ≤ b.max) : b.min < softUpdate b w delta := by
  by_cases hd : 0 ≤ delta
  · have h := soft_update_loss_bound b w delta ⟨hw.le, hmax⟩
    rw [max_eq_left (neg_nonpos.mpr hd), sub_zero] at h
    exact hw.trans_le h
  · rw [soft_update_down_residue b w delta hw (lt_of_not_ge hd)]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hw) (Real.exp_pos _))

/-- Eine Folge lokaler Schritte hat eine untere Schranke aus der Summe
der depressiven Beiträge. Positive Beiträge belasten das Budget nicht. -/
theorem fold_loss_bound (b : WeightBounds) (updates : List ℝ) (w : ℝ)
    (hw : b.min ≤ w ∧ w ≤ b.max) :
    w - depressionPressure updates ≤ updates.foldl (softUpdate b) w := by
  induction updates generalizing w with
  | nil => simp [depressionPressure]
  | cons delta updates ih =>
    have hstep := soft_update_loss_bound b w delta hw
    have htail := ih _ (softUpdate_mem b w delta hw)
    simp only [List.foldl_cons, depressionPressure, List.map_cons, List.sum_cons] at ⊢ htail
    linarith

/-- Die Unterstützung einer reellen Afferenz bleibt unter jeder endlichen
Folge lokaler weicher Gewichtsaktualisierungen erhalten. -/
theorem fold_above_min (b : WeightBounds) (updates : List ℝ) (w : ℝ)
    (hw : b.min < w) (hmax : w ≤ b.max) : b.min < updates.foldl (softUpdate b) w := by
  induction updates generalizing w with
  | nil => exact hw
  | cons delta updates ih =>
    exact ih _ (soft_update_above_min b w delta hw hmax)
      (softUpdate_mem b w delta ⟨hw.le, hmax⟩).2

/-- Eine bekannte Höchstdosis pro depressiver Paargelegenheit liefert die
konservative Verlustgrenze Anzahl mal Höchstdosis. -/
theorem fold_loss_bound_of_uniform_dose (b : WeightBounds) (updates : List ℝ)
    (w dose : ℝ) (hw : b.min ≤ w ∧ w ≤ b.max) (hdose : 0 ≤ dose)
    (h : ∀ delta ∈ updates, -dose ≤ delta) :
    w - (updates.length : ℝ) * dose ≤ updates.foldl (softUpdate b) w := by
  have hm : depressionPressure updates ≤ (updates.length : ℝ) * dose := by
    induction updates with
    | nil => simp [depressionPressure]
    | cons delta rest ih =>
      have hδ : max 0 (-delta) ≤ dose := max_le hdose (by linarith [h delta List.mem_cons_self])
      have ht := ih (fun d hd => h d (List.mem_cons_of_mem delta hd))
      simp only [depressionPressure, List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_succ, add_mul, one_mul] at ⊢ ht
      linarith
  exact (sub_le_sub_left hm w).trans (fold_loss_bound b updates w hw)

private theorem fold_at_min (b : WeightBounds) (updates : List ℝ)
    (h : ∀ delta ∈ updates, delta ≤ 0) : updates.foldl (softUpdate b) b.min = b.min := by
  induction updates with
  | nil => rfl
  | cons delta updates ih =>
    have hd := h delta List.mem_cons_self
    have hstep : softUpdate b b.min delta = b.min := by
      rcases lt_or_eq_of_le hd with hneg | rfl
      · simp [softUpdate, not_le_of_gt hneg]
      · exact softUpdate_zero b b.min ⟨le_rfl, b.min_le_max⟩
    simpa only [List.foldl_cons, hstep] using
      ih (fun d hd' => h d (List.mem_cons_of_mem delta hd'))

/-- Positiver Träger eines ganzzahligen Startgewichts nach reeller
Aktualisierung im Intervall `[0, 2]`, für die diskrete Abrufregel codiert. -/
def localUpdateSupport (w : ℕ) (updates : List ℝ) : ℕ :=
  if 0 < updates.foldl (softUpdate WeightBounds.competition) (w : ℝ) then 1 else 0

theorem local_update_support_iff (w : ℕ) (updates : List ℝ) (hw : w ≤ 2)
    (h : w = 0 → ∀ delta ∈ updates, delta ≤ 0) :
    0 < localUpdateSupport w updates ↔ 0 < w := by
  by_cases hz : w = 0
  · have hfold := fold_at_min WeightBounds.competition updates (h hz)
    change updates.foldl (softUpdate WeightBounds.competition) 0 = 0 at hfold
    simp [localUpdateSupport, hz, hfold]
  · have hp : 0 < w := Nat.pos_of_ne_zero hz
    have hs : 0 < updates.foldl (softUpdate WeightBounds.competition) (w : ℝ) :=
      fold_above_min WeightBounds.competition updates w (by
        change 0 < (w : ℝ)
        exact_mod_cast hp) (by
        change (w : ℝ) ≤ 2
        exact_mod_cast hw)
    simp [localUpdateSupport, hs, hp]

/-- Der diskrete Abruf bleibt bei einem anschließenden lokalen LTP/LTD-Block
erhalten, wenn der Block auf den zuvor stummen Afferenzen keinen positiven
Lerndruck erzeugt. Die Gewichtsschritte werden hier reell ausgewertet. -/
theorem covered_recall_after_local_weight_updates (seed : RecruitedNetwork.Seed)
    (xs : List (RecruitedNetwork.Signal 4)) (cue : Fin 4)
    (incoming : Fin 8 → Fin 4 → List ℝ) (outgoing : Fin 4 → Fin 8 → List ℝ)
    (hin : ∀ i j,
      (RecruitedNetwork.runWith .covered seed (RecruitedNetwork.trainingPairs ++ xs)).incoming i j = 0 →
        ∀ delta ∈ incoming i j, delta ≤ 0)
    (hout : ∀ i j,
      (RecruitedNetwork.runWith .covered seed (RecruitedNetwork.trainingPairs ++ xs)).outgoing i j = 0 →
        ∀ delta ∈ outgoing i j, delta ≤ 0) :
    let before := RecruitedNetwork.runWith .covered seed (RecruitedNetwork.trainingPairs ++ xs)
    let after : RecruitedNetwork.State :=
      ⟨fun i j => localUpdateSupport (before.incoming i j) (incoming i j),
        fun i j => localUpdateSupport (before.outgoing i j) (outgoing i j)⟩
    RecruitedNetwork.readoutWith .covered seed after (RecruitedNetwork.singleton cue) =
      RecruitedNetwork.singleton (seed.output.symm (if cue.val < 2 then 3 else 2)) := by
  dsimp only
  let before := RecruitedNetwork.runWith .covered seed (RecruitedNetwork.trainingPairs ++ xs)
  have hb : RecruitedNetwork.InBounds before :=
    RecruitedNetwork.run_inBounds seed (RecruitedNetwork.trainingPairs ++ xs) .covered
  apply Eq.trans (RecruitedNetwork.readout_sameSupport seed _ ?_ .covered)
    (RecruitedNetwork.covered_recall_preserved seed xs cue)
  exact ⟨fun i j => local_update_support_iff _ _ (hb.1 i j) (hin i j),
    fun i j => local_update_support_iff _ _ (hb.2 i j) (hout i j)⟩

end

end Research.RecruitedRegulation
