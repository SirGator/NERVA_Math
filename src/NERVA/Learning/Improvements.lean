/-
# NERVA — Mathematische Verbesserungen der Regeln

Dieses Modul enthält die **formalisierten mathematischen Verbesserungen** der in
NERVA implementierten Regeln. Jede Verbesserung ersetzt eine nachgewiesene
Unzulänglichkeit durch eine Regel mit strengeren, bewiesenen Eigenschaften:

1. **Weiche Landung der Gewichtsänderung** (ersetzt die harte Beschneidung).
   * Mangel der NERVA-Regel: `applyDelta_quantizes` — die harte Beschneidung bildet
     alle Lerndrücke jenseits der Grenze auf denselben Wert ab; der Lerndruck wird
     quantisiert und geht als Information verloren.
   * Verbesserung: `softUpdate` landet weich (`1 - e^{-δ/room}`), ist streng monoton
     (`softUpdate_strict_up`), 1-Lipschitz (`softStepUp_lipschitz`) und erhält die
     Gewichtsgrenzen (`softUpdate_mem`).

2. **Erwartungstreue Ratenkorrektur** (ersetzt die Korrektur von `pair_stdp`).
   * Mangel der NERVA-Regel: `expectedUpdate_eq` / `expectedUpdate_pos_of_pos` — die
     Korrektur zieht den *ungewichteten* Erwartungswert `K` ab; es bleibt ein positiver
     Restdrift `A·K·e^{-λW}`.
   * Verbesserung: `conditionalCorrectionTerm` zieht den *bedingten* Erwartungswert
     `K/P` ab (`expectedUpdate_eq_zero_with_conditional_correction`).
   * **Nachbesserung vom 25.11.2026:** die Regel wendet seit der stetigen Fenstermaske
     den *maskierten* Kernel `M(t)·e^{-t/τ}` an. Die bedingte Korrektur bezieht sich
     aber auf den *bloßen* Kernel und überkorrigiert deshalb
     (`maskedRateCorrection_le_conditional`). Die Regel korrigiert inzwischen mit dem
     Erwartungswert genau des angewandten Kerns (`maskedRateCorrection`,
     `expectedUpdateMasked_eq_zero`); siehe `NERVA.STDP`.

3. **Stetiges STDP-Fenster** (ersetzt die harte Fensterabbildung).
   * Mangel der NERVA-Regel: die harte Fensterregel `dt ≤ W` ist unstetig; ein Paar
     knapp innerhalb des Fensters löst einen großen Sprung aus, ein Paar knapp
     außerhalb gar keinen.
   * Verbesserung: die Fenstermaske `windowMaskReal` ist stetig
     (`continuous_windowMaskReal`), fällt quadratisch auf `0` am Fensterrand und ist
     durch `1` beschränkt (`windowMaskReal_bounded`). Die Aktualisierung
     `smoothedStdpDelta` ist eine stetige Funktion des Zeitabstands und nie stärker
     als mit der harten Maske (`smoothedStdpDelta_le_hard`).
-/
import Mathlib
import NERVA.Core.Basic
import NERVA.Dynamics.Decay
import NERVA.Learning.STDP
import NERVA.Learning.WeightUpdate

namespace NERVA

noncomputable section

/-! ## 1. Weiche Landung der Gewichtsänderung -/

/-- `1 - e^{-x} ≤ x` für `x ≥ 0`. -/
lemma one_sub_exp_neg_le (x : ℝ) (hx : 0 ≤ x) : 1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- Die weiche Landung ist höchstens so stark wie die harte Beschneidung. Die
Definitionen `softUpdate` und `softStepUp` stehen in [`NERVA.WeightUpdate`](WeightUpdate),
weil die Regel sie verwendet. -/
theorem softUpdate_le_clamp (b : WeightBounds) {w delta : ℝ} (hw : b.min ≤ w ∧ w < b.max)
    (hdelta : 0 ≤ delta) : softUpdate b w delta ≤ b.clamp (w + delta) := by
  have hroom : 0 < b.max - w := by linarith
  have hstep : softStepUp (b.max - w) delta ≤ delta := by
    unfold softStepUp
    have hx : 0 ≤ delta / (b.max - w) := div_nonneg hdelta (le_of_lt hroom)
    have hle : 1 - Real.exp (-(delta / (b.max - w))) ≤ delta / (b.max - w) := by
      have h := Real.add_one_le_exp (-(delta / (b.max - w)))
      linarith
    calc (b.max - w) * (1 - Real.exp (-(delta / (b.max - w))))
        ≤ (b.max - w) * (delta / (b.max - w)) := mul_le_mul_of_nonneg_left hle hroom.le
      _ = delta := by field_simp
  have hs : softUpdate b w delta = w + softStepUp (b.max - w) delta := by
    simp only [softUpdate, if_pos hdelta, if_neg (by linarith : ¬ (b.max - w ≤ 0))]
  unfold WeightBounds.clamp
  by_cases hup : w + delta ≤ b.max
  · have e1 : Min.min b.max (w + delta) = w + delta := min_eq_right hup
    have e2 : Max.max b.min (w + delta) = w + delta := max_eq_right (by linarith)
    rw [hs, e1, e2]
    linarith
  · have e1 : Min.min b.max (w + delta) = b.max := min_eq_left (by linarith)
    have e2 : Max.max b.min b.max = b.max := max_eq_right b.min_le_max
    rw [hs, e1, e2]
    have hlt : softStepUp (b.max - w) delta < b.max - w := softStepUp_lt_room hroom hdelta
    linarith

-- Die bedingte Ratenkorrektur steht in `NERVA.STDP`, weil die Regel sie verwendet.

/-- **Die bedingte Ratenkorrektur macht die Aktualisierung erwartungstreu.**
Die NERVA-Korrektur dagegen lässt den Restdrift `A·K·e^{-λW}` stehen
(`expectedUpdate_eq`).

Dieser Satz beschreibt die *frühere* Regel: die bedingte Korrektur `K/P`. Die
Regel wendet inzwischen den maskierten Kernel an und korrigiert mit dessen
Erwartungswert (`NERVA.STDP.expectedUpdateMasked_eq_zero`); die bedingte Korrektur
überkorrigiert deshalb (`NERVA.STDP.maskedRateCorrection_le_conditional`). -/
theorem expectedUpdate_eq_zero_with_conditional_correction
    (amplitude rate fastTauUs windowUs : ℝ)
    (hrate : 0 < rate) (htau : 0 < fastTauUs) (hw : 0 < windowUs) :
    amplitude * ((∫ t in (0:ℝ)..windowUs,
        poissonAgeDensity rate t * stdpKernelReal t fastTauUs)
      - conditionalCorrectionTerm rate fastTauUs windowUs
        * (∫ t in (0:ℝ)..windowUs, poissonAgeDensity rate t)) = 0 := by
  have hK := rateCorrection_eq_expected_kernel rate fastTauUs windowUs hrate htau
  have hP := poissonPartnerProbability rate windowUs hrate
  have hlt : Real.exp (-rate * windowUs) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    rw [neg_mul]
    exact neg_neg_of_pos (mul_pos hrate hw)
  have hne : 1 - Real.exp (-rate * windowUs) ≠ 0 := by linarith
  have hprod : conditionalCorrectionTerm rate fastTauUs windowUs
      * (1 - Real.exp (-rate * windowUs))
      = rateCorrectionTerm rate fastTauUs windowUs := by
    unfold conditionalCorrectionTerm
    exact div_mul_cancel₀ (rateCorrectionTerm rate fastTauUs windowUs) hne
  rw [hK, hP, hprod]
  ring

/-! ## 3. Stetiges STDP-Fenster -/

/-- Die geglättete STDP-Aktualisierung: der Schritt trägt die stetige Fenstermaske
aus [`NERVA.STDP`](STDP). Rust: `PairStdp::pair_delta`. -/
def smoothedStdpDelta (amplitude tauUs windowUs dtUs : ℝ) : ℝ :=
  amplitude * windowMaskReal dtUs windowUs * stdpKernelReal dtUs tauUs

/-- **Die geglättete Aktualisierung ist nie stärker als die mit der harten Maske.**
Die Maske liegt in `[0,1]` und ist im Inneren des Fensters `1`. -/
theorem smoothedStdpDelta_le_hard (amplitude tauUs windowUs dtUs : ℝ) (hw : 0 < windowUs)
    (ha : 0 ≤ amplitude) (ht : 0 < tauUs) (h1 : 0 ≤ dtUs) (h2 : dtUs < windowUs) :
    smoothedStdpDelta amplitude tauUs windowUs dtUs
      ≤ amplitude * stdpKernelReal dtUs tauUs := by
  have hmem := windowMaskReal_mem windowUs dtUs hw h1 h2
  have hk : 0 ≤ stdpKernelReal dtUs tauUs := by
    unfold stdpKernelReal
    exact (Real.exp_pos _).le
  unfold smoothedStdpDelta
  have hmul := mul_le_mul_of_nonneg_left hmem.2 (mul_nonneg ha hk)
  nlinarith [hmul]

end
end NERVA
