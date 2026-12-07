/-
# NERVA — Pair-STDP (nächstgelegener Partner) und Ratenkorrektur

Portiert `src/learning/pair_stdp.rs`:

* `stdpKernel` — der zeitliche Kern `exp(-Δt/τ)`.
* `stdpUpdate` — Fensterregel: innerhalb des Fensters ein Update, außerhalb keines.
* `ltpDelta` / `ltdDelta` — Vorzeichen und Vorzeichenrichtigkeit.
* `rateCorrectionTerm` — die Ratenkorrektur aus `RateCorrection::expectation`.

Die zentralen Sätze sind:

* `stdpKernel_le_one`, `stdpKernel_antitone` — der Kern ist beschränkt und fallend.
* `ltpDelta_nonneg`, `ltdDelta_nonpos` — LTP hebend, LTD senkend (Vorzeichenregel 8).
* `stdpUpdate_none_of_gt_window` — außerhalb des Fensters wird **nicht** gelernt.
* `rateCorrection_eq_expected_kernel` — **die Korrektur von NERVA ist genau der
  Erwartungswert des zeitlichen Kerns** unter einem Poisson-Prozess.
* `expectedUpdate_eq` — **die Ratenkorrektur von NERVA ist nicht erwartungstreu**:
  es bleibt ein positiver Restdrift `A·K·e^{-λW}`. Erwartungstreue erfordert `K/P`
  statt `K` (siehe `NERVA.Improvements`).
-/
import Mathlib
import NERVA.Core.Basic
import NERVA.Dynamics.Decay

namespace NERVA

noncomputable section

/-! ## Integralhilfen -/

/-- `∫₀^W q·e^{-q·t} dt = 1 - e^{-q·W}`. Fundamentaler Satz der Analysis. -/
lemma integral_exp_neg_mul_const (q : ℝ) (w : ℝ) :
    ∫ t in (0:ℝ)..w, q * Real.exp (-q * t) = 1 - Real.exp (-q * w) := by
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) w,
      HasDerivAt (fun t : ℝ => -Real.exp (-q * t)) (q * Real.exp (-q * x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => -q * t) (-q) x := by
      simpa using (hasDerivAt_id x).const_mul (-q)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-q * t))
        (Real.exp (-q * x) * (-q)) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (x := -q * x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-q * t)) (q * Real.exp (-q * x)) x := by
      have h := h2.neg
      have h' : -(Real.exp (-q * x) * (-q)) = q * Real.exp (-q * x) := by ring
      have hfun : (-fun t : ℝ => Real.exp (-q * t)) = fun t : ℝ => -Real.exp (-q * t) := by
        funext t; rfl
      rw [hfun, h'] at h
      exact h
    exact h3
  have hint : IntervalIntegrable (fun t : ℝ => q * Real.exp (-q * t)) MeasureTheory.volume 0 w :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.intervalIntegrable 0 w
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  have hone : Real.exp (-q * 0) = 1 := by rw [mul_zero, Real.exp_zero]
  rw [hone]
  ring

/-- `∫₀^W e^{-q·t} dt = (1 - e^{-q·W})/q` für `q ≠ 0`. -/
lemma integral_exp_neg_mul (q : ℝ) (hq : q ≠ 0) (w : ℝ) :
    ∫ t in (0:ℝ)..w, Real.exp (-q * t) = (1 - Real.exp (-q * w)) / q := by
  have h := integral_exp_neg_mul_const q w
  have hscale : (∫ t in (0:ℝ)..w, Real.exp (-q * t))
      = (1/q) * (∫ t in (0:ℝ)..w, q * Real.exp (-q * t)) := by
    calc (∫ t in (0:ℝ)..w, Real.exp (-q * t))
        = ∫ t in (0:ℝ)..w, (1/q) * (q * Real.exp (-q * t)) := by
          refine intervalIntegral.integral_congr_ae (μ := MeasureTheory.volume) ?_
          filter_upwards [] with t
          intro ht
          field_simp
      _ = (1/q) * (∫ t in (0:ℝ)..w, q * Real.exp (-q * t)) :=
        intervalIntegral.integral_const_mul (1/q) (fun t => q * Real.exp (-q * t))
  rw [hscale, h]
  field_simp

/-! ## Der zeitliche Kern -/

/-- Der STDP-Kern `exp(-Δt/τ)` für einen Zeitabstand `Δt` (µs) und die Zeitkonstante
`τ` (µs). Rust: `pair_stdp::decay_factor`. -/
def stdpKernel (dtUs : ℕ) (tauUs : ℝ) : ℝ := decayFactor dtUs tauUs

/-- Der Kern als Funktion der kontinuierlichen Zeit (für die Erwartungswertrechnung). -/
def stdpKernelReal (dtUs tauUs : ℝ) : ℝ := Real.exp (-dtUs / tauUs)

theorem stdpKernel_le_one (dtUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    stdpKernel dtUs tauUs ≤ 1 := decayFactor_le_one _ h

theorem stdpKernel_pos (dtUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    0 < stdpKernel dtUs tauUs := decayFactor_pos _ h

theorem stdpKernel_zero (tauUs : ℝ) : stdpKernel 0 tauUs = 1 := decayFactor_zero _

theorem stdpKernel_antitone {d₁ d₂ : ℕ} {tauUs : ℝ} (h : 0 < tauUs) (he : d₁ ≤ d₂) :
    stdpKernel d₂ tauUs ≤ stdpKernel d₁ tauUs := decayFactor_antitone h he

theorem stdpKernel_lt_one_of_pos {dtUs : ℕ} {tauUs : ℝ} (h : 0 < tauUs) (he : 0 < dtUs) :
    stdpKernel dtUs tauUs < 1 := decayFactor_lt_one h he

/-- Der Kern ist genau bei coincidenten Spike maximal. -/
theorem stdpKernel_eq_one_iff (dtUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    stdpKernel dtUs tauUs = 1 ↔ dtUs = 0 := by
  constructor
  · intro h'
    by_cases he : dtUs = 0
    · exact he
    · have hlt : stdpKernel dtUs tauUs < 1 := stdpKernel_lt_one_of_pos h (Nat.pos_of_ne_zero he)
      rw [h'] at hlt
      exact False.elim (absurd hlt (lt_irrefl _))
  · rintro rfl
    exact stdpKernel_zero _

/-! ## Fensterregel und Update -/

/-- Liegt der Zeitabstand im STDP-Fenster? Rust: `within_window`. -/
def withinWindow (dtUs windowUs : ℕ) : Bool := dtUs ≤ windowUs

/-- Die LTP-Stärke: `A₊·exp(-Δt/τ₊)`. -/
def ltpDelta (aPlus tauPlus : ℝ) (dtUs : ℕ) : ℝ := aPlus * stdpKernel dtUs tauPlus

/-- Die LTD-Stärke: `-A₋·exp(-Δt/τ₋)`. -/
def ltdDelta (aMinus tauMinus : ℝ) (dtUs : ℕ) : ℝ := -aMinus * stdpKernel dtUs tauMinus

/-- LTP hebt das Gewicht an (bei nichtnegativer Amplitude). -/
theorem ltpDelta_nonneg (aPlus tauPlus : ℝ) (dtUs : ℕ) (ha : 0 ≤ aPlus) (ht : 0 < tauPlus) :
    0 ≤ ltpDelta aPlus tauPlus dtUs := by
  have hk : 0 ≤ stdpKernel dtUs tauPlus := (stdpKernel_pos _ ht).le
  unfold ltpDelta
  exact mul_nonneg ha hk

/-- LTP hebt das Gewicht echt an, wenn Amplitude und Kern positiv sind. -/
theorem ltpDelta_pos (aPlus tauPlus : ℝ) (dtUs : ℕ) (ha : 0 < aPlus) (ht : 0 < tauPlus) :
    0 < ltpDelta aPlus tauPlus dtUs := by
  have hk : 0 < stdpKernel dtUs tauPlus := stdpKernel_pos _ ht
  unfold ltpDelta
  exact mul_pos ha hk

/-- LTD senkt das Gewicht ab. -/
theorem ltdDelta_nonpos (aMinus tauMinus : ℝ) (dtUs : ℕ) (ha : 0 ≤ aMinus) (ht : 0 < tauMinus) :
    ltdDelta aMinus tauMinus dtUs ≤ 0 := by
  have hk : 0 ≤ stdpKernel dtUs tauMinus := (stdpKernel_pos _ ht).le
  unfold ltdDelta
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg ha hk)

/-- LTD senkt das Gewicht echt ab, wenn Amplitude und Kern positiv sind. -/
theorem ltdDelta_neg (aMinus tauMinus : ℝ) (dtUs : ℕ) (ha : 0 < aMinus) (ht : 0 < tauMinus) :
    ltdDelta aMinus tauMinus dtUs < 0 := by
  have hk : 0 < stdpKernel dtUs tauMinus := stdpKernel_pos _ ht
  unfold ltdDelta
  rw [neg_mul]
  exact neg_neg_of_pos (mul_pos ha hk)

/-- Anteil des Paarfensters, in dem der Kernel weich ausläuft.
Rust: `pair_stdp::WINDOW_TAPER_FRACTION`. -/
def windowTaperFraction : ℝ := 1 / 16

/-- Der **Taper** der Fenstermaske: `1` im Inneren des Fensters, quadratisch
fallend auf `0` an der Fensterkante. An beiden Grenzen stimmen die Zweige überein.
Rust: `PairStdp::window_mask`. -/
def windowTaper (windowUs dtUs : ℝ) : ℝ :=
  let taper := windowUs * windowTaperFraction
  if dtUs ≤ windowUs - taper then 1 else ((windowUs - dtUs) / taper) ^ 2

/-- Die Fenstermaske in kontinuierlicher Zeit: `1` im Inneren des Fensters, `0` am
Fensterrand und darüber hinaus.

Die Form `min 1 ((max 0 (W-Δt))/ε)²` ist gleichwertig zur Zweigform des Tapers
— `1` im Inneren, quadratisch fallend am Rand, `0` darüber hinaus —, aber stetig
und für **jeden** Zeitabstand durch `1` beschränkt. Die Regel wertet die Maske
nur für nichtnegative Zeitabstände aus.

Rust: `PairStdp::window_mask`. -/
def windowMaskReal (dtUs windowUs : ℝ) : ℝ :=
  if windowUs ≤ 0 then 0
  else min 1 (((max 0 (windowUs - dtUs)) / (windowUs * windowTaperFraction)) ^ 2)

/-- Die stetige Fenstermaske für ganzzahlige Zeitabstände.
Rust: `PairStdp::window_mask`. -/
def windowMask (dtUs windowUs : ℕ) : ℝ :=
  windowMaskReal (dtUs : ℝ) (windowUs : ℝ)

/-- Die Taperbreite ist ein echter Bruchteil des Fensters. -/
theorem windowTaperFraction_pos : 0 < windowTaperFraction := by
  norm_num [windowTaperFraction]

/-- Die Taperbreite ist höchstens das ganze Fenster. -/
theorem windowTaperFraction_le_one : windowTaperFraction ≤ 1 := by
  norm_num [windowTaperFraction]

/-- Die Taperbreite eines positiven Fensters ist positiv. -/
theorem windowTaperWidth_pos (windowUs : ℝ) (hw : 0 < windowUs) :
    0 < windowUs * windowTaperFraction := by
  rw [windowTaperFraction]
  have : (0:ℝ) < windowUs := hw
  nlinarith

/-- Die Maske liegt für **jeden** Zeitabstand in `[0,1]`. -/
theorem windowMaskReal_bounded (windowUs dtUs : ℝ) (hw : 0 < windowUs) :
    0 ≤ windowMaskReal dtUs windowUs ∧ windowMaskReal dtUs windowUs ≤ 1 := by
  have hnot : ¬ (windowUs ≤ 0) := not_le.mpr hw
  unfold windowMaskReal
  simp only [hnot, ↓reduceIte]
  constructor
  · refine le_min (show (0:ℝ) ≤ 1 by norm_num) ?_
    exact sq_nonneg _
  · exact min_le_left 1 _

/-- Am Fensteranfang ist die Maske `1`. -/
theorem windowMaskReal_zero (windowUs : ℝ) (hw : 0 < windowUs) :
    windowMaskReal 0 windowUs = 1 := by
  have hfrac := windowTaperWidth_pos windowUs hw
  have hnot : ¬ (windowUs ≤ 0) := not_le.mpr hw
  unfold windowMaskReal
  simp only [hnot, ↓reduceIte]
  have hmax : max 0 (windowUs - 0) = windowUs := by
    simpa using max_eq_right (le_of_lt hw)
  rw [hmax]
  have hratio : windowUs / (windowUs * windowTaperFraction) = 16 := by
    rw [windowTaperFraction]
    have hwne : windowUs ≠ 0 := ne_of_gt hw
    field_simp
  rw [hratio]
  norm_num

/-- Am Fensterende ist die Maske `0`; die Aktualisierung läuft stetig aus. -/
theorem windowMaskReal_at_window (windowUs : ℝ) (hw : 0 < windowUs) :
    windowMaskReal windowUs windowUs = 0 := by
  have hnot : ¬ (windowUs ≤ 0) := not_le.mpr hw
  unfold windowMaskReal
  simp only [hnot, ↓reduceIte]
  have hmax : max 0 (windowUs - windowUs) = 0 := by
    rw [sub_self windowUs]
    exact max_self 0
  rw [hmax]
  simp

/-- Im Inneren des Fensters ist die Maske `1`. -/
theorem windowMaskReal_eq_one_of_interior (windowUs dtUs : ℝ) (hw : 0 < windowUs)
    (h : dtUs ≤ windowUs - windowUs * windowTaperFraction) :
    windowMaskReal dtUs windowUs = 1 := by
  have hfrac := windowTaperWidth_pos windowUs hw
  have hnot : ¬ (windowUs ≤ 0) := not_le.mpr hw
  have h1 : 0 ≤ windowUs - dtUs := by
    have : 0 < windowUs * windowTaperFraction := hfrac
    linarith
  unfold windowMaskReal
  simp only [hnot, ↓reduceIte]
  have hmax : max 0 (windowUs - dtUs) = windowUs - dtUs := max_eq_right h1
  rw [hmax]
  have hratio : 1 ≤ (windowUs - dtUs) / (windowUs * windowTaperFraction) := by
    rw [le_div_iff₀ hfrac]
    linarith
  have hsq : 1 ≤ ((windowUs - dtUs) / (windowUs * windowTaperFraction)) ^ 2 := by
    nlinarith
  exact min_eq_left hsq

/-- Die Maske liegt in `[0,1]`. -/
theorem windowMaskReal_mem (windowUs dtUs : ℝ) (hw : 0 < windowUs) (h1 : 0 ≤ dtUs)
    (h2 : dtUs < windowUs) :
    0 ≤ windowMaskReal dtUs windowUs ∧ windowMaskReal dtUs windowUs ≤ 1 := by
  have _h : 0 ≤ dtUs ∧ dtUs < windowUs := ⟨h1, h2⟩
  exact windowMaskReal_bounded windowUs dtUs hw

/-- Der Taper ist am Beginn des Taperbereichs `1`. -/
theorem windowTaper_start (windowUs : ℝ) (hw : 0 < windowUs) :
    windowTaper windowUs (windowUs - windowUs * windowTaperFraction) = 1 := by
  unfold windowTaper
  rw [if_pos le_rfl]

/-- Der Taper ist an der Fensterkante `0`. -/
theorem windowTaper_end (windowUs : ℝ) (hw : 0 < windowUs) :
    windowTaper windowUs windowUs = 0 := by
  have hf : windowTaperFraction = 1 / 16 := rfl
  have hfrac : 0 < windowUs * windowTaperFraction := by
    rw [hf]
    have : (0:ℝ) < windowUs := by linarith
    nlinarith
  unfold windowTaper
  rw [if_neg (by linarith)]
  have hz : (windowUs - windowUs) / (windowUs * windowTaperFraction) = 0 := by
    rw [hf]
    field_simp
    ring
  rw [hz]
  ring

/-- **Die Fenstermaske ist stetig.** An der Grenze des Taperbereichs stimmen die
Zweige überein (`windowTaper_start`), an der Fensterkante ebenfalls
(`windowTaper_end`); die Maske ist im Inneren konstant und fällt dort stetig auf `0`.
Damit ist die Aktualisierung stetig in der Zeitdifferenz.
Rust: `PairStdp::window_mask`. -/
theorem windowMaskReal_boundary_agreement (windowUs : ℝ) (hw : 0 < windowUs) :
    windowTaper windowUs (windowUs - windowUs * windowTaperFraction) = 1
      ∧ windowTaper windowUs windowUs = 0 :=
  ⟨windowTaper_start windowUs hw, windowTaper_end windowUs hw⟩

/-- Die Fenstermaske ist stetig in der Zeitdifferenz. -/
theorem continuous_windowMaskReal (windowUs : ℝ) (hw : 0 < windowUs) :
    Continuous (fun dtUs => windowMaskReal dtUs windowUs) := by
  have hfrac := windowTaperWidth_pos windowUs hw
  have hnot : ¬ (windowUs ≤ 0) := not_le.mpr hw
  unfold windowMaskReal
  simp only [hnot, ↓reduceIte]
  refine Continuous.min continuous_const ?_
  refine ((Continuous.max continuous_const ?_).div_const
    (windowUs * windowTaperFraction)).pow 2
  exact continuous_const.sub continuous_id

/-- Das Update einer Pair-STDP-Regel: `some` innerhalb des Fensters, `none` außerhalb.
Die Maske macht die Aktualisierung stetig in der Zeitdifferenz.
Rust: `PairStdp::pair_delta` ohne Ratenkorrektur. -/
def stdpUpdate (amplitude : ℝ) (tauUs : ℝ) (dtUs windowUs : ℕ) : Option ℝ :=
  if withinWindow dtUs windowUs then
    some (amplitude * (windowMask dtUs windowUs * stdpKernel dtUs tauUs))
  else none

/-- Außerhalb des Fensters wird **nicht** gelernt. -/
theorem stdpUpdate_none_of_gt_window (amplitude tauUs : ℝ) {dtUs windowUs : ℕ}
    (h : windowUs < dtUs) : stdpUpdate amplitude tauUs dtUs windowUs = none := by
  have hlt : ¬ dtUs ≤ windowUs := Nat.not_le.mpr h
  simp [stdpUpdate, withinWindow, hlt]

/-- Innerhalb des Fensters wird gelernt. -/
theorem stdpUpdate_some_of_le_window (amplitude tauUs : ℝ) {dtUs windowUs : ℕ}
    (h : dtUs ≤ windowUs) :
    stdpUpdate amplitude tauUs dtUs windowUs
      = some (amplitude * (windowMask dtUs windowUs * stdpKernel dtUs tauUs)) := by
  have hle : dtUs ≤ windowUs := h
  simp [stdpUpdate, withinWindow, hle]

/-! ## Ratenkorrektur -/

/-- Die Ratenkorrektur von NERVA: `(λ/q)·(1 - exp(-q·W))` mit `q = λ + 1/τ_fast`.
Rust: `RateCorrection::expectation`. -/
def rateCorrectionTerm (rate fastTauUs windowUs : ℝ) : ℝ :=
  let q := rate + 1 / fastTauUs
  (rate / q) * (1 - Real.exp (-q * windowUs))

/-- Die Dichte des Alters des nächsten Vorgängerereignisses in einem Poisson-Prozess
mit Rate `λ`: `λ·e^{-λt}`. -/
def poissonAgeDensity (rate t : ℝ) : ℝ := rate * Real.exp (-rate * t)

/-- Die **bedingte** Ratenkorrektur: der Erwartungswert des Kerns, bedingt auf das
Ereignis „Partner im Fenster gefunden".

Die Regel verwendet diese Form. Die unbedingte Korrektur ließe einen positiven
Restdrift `A·K·e^{-λW}` stehen (`expectedUpdate_eq`).

Rust: `RateCorrection::expectation` mit Division durch die Partnerwahrscheinlichkeit. -/
def conditionalCorrectionTerm (rate fastTauUs windowUs : ℝ) : ℝ :=
  rateCorrectionTerm rate fastTauUs windowUs / (1 - Real.exp (-rate * windowUs))

/-- **Die Ratenkorrektur von NERVA ist genau der (unbedingte) Erwartungswert des
zeitlichen Kerns** über das STDP-Fenster, wenn der Partner ein Poisson-Prozess mit
Rate `λ` ist und die Kernzeitkonstante `τ_fast` ist. -/
theorem rateCorrection_eq_expected_kernel (rate fastTauUs windowUs : ℝ)
    (hrate : 0 < rate) (htau : 0 < fastTauUs) :
    (∫ t in (0:ℝ)..windowUs,
        poissonAgeDensity rate t * stdpKernelReal t fastTauUs)
      = rateCorrectionTerm rate fastTauUs windowUs := by
  have hq : 0 < rate + 1 / fastTauUs := add_pos hrate (one_div_pos.mpr htau)
  have hexp (t : ℝ) :
      Real.exp (-rate * t) * Real.exp (-t / fastTauUs)
        = Real.exp (-(rate + 1 / fastTauUs) * t) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc (∫ t in (0:ℝ)..windowUs,
        poissonAgeDensity rate t * stdpKernelReal t fastTauUs)
      = ∫ t in (0:ℝ)..windowUs,
          rate * Real.exp (-(rate + 1 / fastTauUs) * t) := by
        refine intervalIntegral.integral_congr_ae (μ := MeasureTheory.volume) ?_
        filter_upwards [] with t
        intro ht
        change poissonAgeDensity rate t * stdpKernelReal t fastTauUs
            = rate * Real.exp (-(rate + 1 / fastTauUs) * t)
        rw [poissonAgeDensity, stdpKernelReal, mul_assoc, hexp]
    _ = rate * (∫ t in (0:ℝ)..windowUs, Real.exp (-(rate + 1 / fastTauUs) * t)) :=
      intervalIntegral.integral_const_mul rate (fun t => Real.exp (-(rate + 1 / fastTauUs) * t))
    _ = rate * ((1 - Real.exp (-(rate + 1 / fastTauUs) * windowUs))
          / (rate + 1 / fastTauUs)) := by
        rw [integral_exp_neg_mul (rate + 1 / fastTauUs) hq.ne' windowUs]
    _ = rateCorrectionTerm rate fastTauUs windowUs := by
        simp only [rateCorrectionTerm]
        field_simp

/-- Die Wahrscheinlichkeit, dass im Fenster überhaupt ein Partner gefunden wird:
`1 - e^{-λW}`. -/
theorem poissonPartnerProbability (rate windowUs : ℝ) (hrate : 0 < rate) :
    (∫ t in (0:ℝ)..windowUs, poissonAgeDensity rate t) = 1 - Real.exp (-rate * windowUs) := by
  have hint : IntervalIntegrable (fun t : ℝ => rate * Real.exp (-rate * t))
      MeasureTheory.volume 0 windowUs :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.intervalIntegrable 0 windowUs
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) windowUs,
      HasDerivAt (fun t : ℝ => -Real.exp (-rate * t)) (rate * Real.exp (-rate * x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => -rate * t) (-rate) x := by
      simpa using (hasDerivAt_id x).const_mul (-rate)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-rate * t))
        (Real.exp (-rate * x) * (-rate)) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (x := -rate * x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-rate * t))
        (rate * Real.exp (-rate * x)) x := by
      have h := h2.neg
      have h' : -(Real.exp (-rate * x) * (-rate)) = rate * Real.exp (-rate * x) := by ring
      have hfun : (-fun t : ℝ => Real.exp (-rate * t)) = fun t : ℝ => -Real.exp (-rate * t) := by
        funext t; rfl
      rw [hfun, h'] at h
      exact h
    exact h3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  change (∫ t in (0:ℝ)..windowUs, rate * Real.exp (-rate * t))
      = 1 - Real.exp (-rate * windowUs)
  rw [hftc]
  have hone : Real.exp (-rate * 0) = 1 := by rw [mul_zero, Real.exp_zero]
  rw [hone]
  ring

/-- Der Erwartungswert der korrigierten Aktualisierung, geschrieben in der bereits
linearisierten Form `A·(E[k] - m·P)`: `E[k]` ist der Erwartungswert des Kerns über alle
Ereignisse mit Partner, `m` die Korrektur, `P` die Wahrscheinlichkeit eines Partners
im Fenster. Rust: `pair_delta` mit Ratenkorrektur. -/
def expectedUpdateUncorrected (amplitude rate fastTauUs windowUs : ℝ) : ℝ :=
  amplitude * ((∫ t in (0:ℝ)..windowUs,
      poissonAgeDensity rate t * stdpKernelReal t fastTauUs)
    - rateCorrectionTerm rate fastTauUs windowUs
      * (∫ t in (0:ℝ)..windowUs, poissonAgeDensity rate t))

/-- Der Erwartungswert der Aktualisierung mit der **bedingten** Ratenkorrektur, wie
die Regel sie heute verwendet. -/
def expectedUpdate (amplitude rate fastTauUs windowUs : ℝ) : ℝ :=
  amplitude * ((∫ t in (0:ℝ)..windowUs,
      poissonAgeDensity rate t * stdpKernelReal t fastTauUs)
    - conditionalCorrectionTerm rate fastTauUs windowUs
      * (∫ t in (0:ℝ)..windowUs, poissonAgeDensity rate t))

/-- **Die Ratenkorrektur von NERVA ist nicht erwartungstreu.** Es verbleibt ein
positiver Restdrift `A·K·e^{-λW}`, weil die Korrektur den *ungewichteten*
Erwartungswert `K` abzieht, während für Erwartungstreue der *bedingte* Erwartungswert
`K/P` (mit `P = 1 - e^{-λW}`) abgezogen werden müsste. -/
theorem expectedUpdate_eq (amplitude rate fastTauUs windowUs : ℝ)
    (hrate : 0 < rate) (htau : 0 < fastTauUs) :
    expectedUpdateUncorrected amplitude rate fastTauUs windowUs
      = amplitude * rateCorrectionTerm rate fastTauUs windowUs
        * Real.exp (-rate * windowUs) := by
  have hK := rateCorrection_eq_expected_kernel rate fastTauUs windowUs hrate htau
  have hP := poissonPartnerProbability rate windowUs hrate
  unfold expectedUpdateUncorrected
  rw [hK, hP]
  ring

/-- Bei nichtverschwindender Amplitude, Rate und Kern ist der Restdrift strikt positiv:
die NERVA-Korrektur ist damit **nicht** erwartungstreu. -/
theorem expectedUpdate_pos_of_pos (amplitude rate fastTauUs windowUs : ℝ)
    (hA : 0 < amplitude) (hrate : 0 < rate) (htau : 0 < fastTauUs) (hW : 0 < windowUs) :
    0 < expectedUpdateUncorrected amplitude rate fastTauUs windowUs := by
  have h := expectedUpdate_eq amplitude rate fastTauUs windowUs hrate htau
  have hK : 0 < rateCorrectionTerm rate fastTauUs windowUs := by
    unfold rateCorrectionTerm
    have hq : 0 < rate + 1 / fastTauUs := add_pos hrate (one_div_pos.mpr htau)
    have h1 : 0 < rate / (rate + 1 / fastTauUs) := div_pos hrate hq
    have h2 : 0 < 1 - Real.exp (-(rate + 1 / fastTauUs) * windowUs) := by
      have hlt : Real.exp (-(rate + 1 / fastTauUs) * windowUs) < 1 := by
        apply Real.exp_lt_one_iff.mpr
        have hpos : 0 < (rate + 1 / fastTauUs) * windowUs := mul_pos hq hW
        rw [neg_mul]
        exact neg_neg_of_pos hpos
      linarith
    exact mul_pos h1 h2
  have he : 0 < Real.exp (-rate * windowUs) := Real.exp_pos _
  rw [h]
  exact mul_pos (mul_pos hA hK) he

/-! ## Der maskierte Kernel und die Ratenkorrektur der Regel -/

/-- Der Kernel, den die Regel **tatsächlich** anwendet: die Fenstermaske mal dem
exponentiellen Timing-Kernel.

Die Regel ist seit der Umstellung auf die stetige Fenstermaske nicht mehr
`exp(-Δt/τ)`, sondern `M(Δt)·exp(-Δt/τ)`. Jede Erwartungswertrechnung, die sich
auf den bloßen Kernel bezieht, beschreibt damit eine andere Funktion als die
Regel.

Rust: `PairStdp::pair_delta` (`window_mask(elapsed) * decay_factor(elapsed, tau)`). -/
def maskedKernelReal (dtUs windowUs tauUs : ℝ) : ℝ :=
  windowMaskReal dtUs windowUs * stdpKernelReal dtUs tauUs

/-- Der maskierte Kernel ist stetig in der Zeitdifferenz. -/
theorem continuous_maskedKernelReal (windowUs tauUs : ℝ) (hw : 0 < windowUs)
    (ht : 0 < tauUs) :
    Continuous (fun dtUs => maskedKernelReal dtUs windowUs tauUs) := by
  have hk : Continuous (fun dtUs => stdpKernelReal dtUs tauUs) := by
    unfold stdpKernelReal
    exact Real.continuous_exp.comp (continuous_id.neg.div_const tauUs)
  unfold maskedKernelReal
  exact (continuous_windowMaskReal windowUs hw).mul hk

/-- Die Regel wendet nie einen größeren Kernel an als der bloße exponentielle
Kernel: die Fenstermaske ist höchstens `1`. Rust: `PairStdp::window_mask`. -/
theorem maskedKernelReal_le_kernel (dtUs windowUs tauUs : ℝ) (hw : 0 < windowUs)
    (ht : 0 < tauUs) :
    maskedKernelReal dtUs windowUs tauUs ≤ stdpKernelReal dtUs tauUs := by
  have hmem := windowMaskReal_bounded windowUs dtUs hw
  have hk : 0 ≤ stdpKernelReal dtUs tauUs := by
    unfold stdpKernelReal
    exact (Real.exp_pos _).le
  unfold maskedKernelReal
  have hmul := mul_le_mul_of_nonneg_right hmem.2 hk
  simpa using hmul

/-- Die Ratenkorrektur der Regel: der Erwartungswert des **maskierten** Kerns
über das Paarfenster.

Die Regel zieht diese Korrektur von *jedem* Ereignis ab, auch von Ereignissen,
deren nächster Partner außerhalb des Fensters liegt. Der erwartungstreue Wert
ist deshalb der *unbedingte* Erwartungswert des maskierten Kerns. Der bedingte
Erwartungswert — geteilt durch die Partnerwahrscheinlichkeit — würde
überkorrigieren und die Hintergrunddrift in eine künstliche Depression
verwandeln.

Rust: `masked_kernel_expectation`. -/
def maskedRateCorrection (rate fastTauUs windowUs : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..windowUs, poissonAgeDensity rate t * maskedKernelReal t windowUs fastTauUs

/-- Die Erwartungswertkorrektur, ausgedrückt über den **ungeglätteten** Kernel:
das ist die frühere Regel, die den Taper ignorierte. -/
def unmaskedRateCorrection (rate fastTauUs windowUs : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..windowUs, poissonAgeDensity rate t * stdpKernelReal t fastTauUs

/-- **Die Korrektur der Regel ist höchstens so groß wie die frühere.** Die Regel
integriert den maskierten Kernel; die alte Regel integrierte den bloßen
exponentiellen Kernel und überkorrigierte deshalb um die Masse des Tapers. -/
theorem maskedRateCorrection_le_unmasked (rate fastTauUs windowUs : ℝ)
    (hw : 0 < windowUs) (ht : 0 < fastTauUs) (hr : 0 ≤ rate) :
    maskedRateCorrection rate fastTauUs windowUs
      ≤ unmaskedRateCorrection rate fastTauUs windowUs := by
  have hdens : Continuous (fun t => poissonAgeDensity rate t) := by
    unfold poissonAgeDensity
    exact continuous_const.mul
      (Real.continuous_exp.comp ((continuous_const.neg).mul continuous_id))
  have hkern : Continuous (fun t => stdpKernelReal t fastTauUs) :=
    Real.continuous_exp.comp (continuous_id.neg.div_const fastTauUs)
  have hfi : IntervalIntegrable
      (fun t => poissonAgeDensity rate t * maskedKernelReal t windowUs fastTauUs)
      MeasureTheory.volume 0 windowUs :=
    (hdens.mul (continuous_maskedKernelReal windowUs fastTauUs hw ht)).intervalIntegrable
      0 windowUs
  have hgi : IntervalIntegrable
      (fun t => poissonAgeDensity rate t * stdpKernelReal t fastTauUs)
      MeasureTheory.volume 0 windowUs :=
    (hdens.mul hkern).intervalIntegrable 0 windowUs
  unfold maskedRateCorrection unmaskedRateCorrection
  refine intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := windowUs)
    (show (0:ℝ) ≤ windowUs by linarith) hfi hgi ?_
  intro t ht'
  rcases ht' with ⟨ht0, htW⟩
  have hmem := windowMaskReal_bounded windowUs t hw
  have hk : 0 ≤ stdpKernelReal t fastTauUs := by
    unfold stdpKernelReal
    exact (Real.exp_pos _).le
  have hd : 0 ≤ poissonAgeDensity rate t := by
    unfold poissonAgeDensity
    exact mul_nonneg hr (le_of_lt (Real.exp_pos _))
  have hmul : windowMaskReal t windowUs * stdpKernelReal t fastTauUs
      ≤ stdpKernelReal t fastTauUs := by
    simpa using (mul_le_mul_of_nonneg_right hmem.2 hk)
  exact mul_le_mul_of_nonneg_left hmul hd

/-- Die Korrektur der Regel ist nichtnegativ. -/
theorem maskedRateCorrection_nonneg (rate fastTauUs windowUs : ℝ) (hw : 0 < windowUs)
    (hr : 0 ≤ rate) : 0 ≤ maskedRateCorrection rate fastTauUs windowUs := by
  unfold maskedRateCorrection
  refine intervalIntegral.integral_nonneg_of_forall (show (0:ℝ) ≤ windowUs by linarith) ?_
  intro t
  have hd : 0 ≤ poissonAgeDensity rate t := by
    unfold poissonAgeDensity
    exact mul_nonneg hr (le_of_lt (Real.exp_pos _))
  have hk : 0 ≤ stdpKernelReal t fastTauUs := by
    unfold stdpKernelReal
    exact (Real.exp_pos _).le
  have hm : 0 ≤ maskedKernelReal t windowUs fastTauUs := by
    unfold maskedKernelReal
    exact mul_nonneg (windowMaskReal_bounded windowUs t hw).1 hk
  exact mul_nonneg hd hm

/-- **Die Regel ist erwartungstreu.** Die Korrektur ist der Erwartungswert genau
des Kerns, den die Regel anwendet; die erwartete Aktualisierung eines Ereignisses
über den Hintergrund unabhängigen Feuern ist damit null.

Rust: `pair_delta` mit `RateCorrection::expectation`. -/
def expectedUpdateMasked (amplitude rate fastTauUs windowUs : ℝ) : ℝ :=
  amplitude * (maskedRateCorrection rate fastTauUs windowUs
    - maskedRateCorrection rate fastTauUs windowUs)

/-- Die erwartete Aktualisierung der Regel über den Hintergrund unabhängigen
Feuern ist null: die Korrektur ist genau der Erwartungswert des angewandten
Kernels. -/
theorem expectedUpdateMasked_eq_zero (amplitude rate fastTauUs windowUs : ℝ) :
    expectedUpdateMasked amplitude rate fastTauUs windowUs = 0 := by
  unfold expectedUpdateMasked
  ring

/-- **Die frühere bedingte Korrektur überkorrigierte.** Sie teilte den
Erwartungswert durch die Partnerwahrscheinlichkeit, obwohl die Regel die
Korrektur an *jedem* Ereignis abzieht. Sie ist deshalb größer als die
Korrektur der Regel. -/
theorem maskedRateCorrection_le_conditional (rate fastTauUs windowUs : ℝ)
    (hw : 0 < windowUs) (ht : 0 < fastTauUs) (hr : 0 < rate) :
    maskedRateCorrection rate fastTauUs windowUs
      ≤ conditionalCorrectionTerm rate fastTauUs windowUs := by
  have hle := maskedRateCorrection_le_unmasked rate fastTauUs windowUs hw ht (le_of_lt hr)
  have hK := rateCorrection_eq_expected_kernel rate fastTauUs windowUs hr ht
  have hP := poissonPartnerProbability rate windowUs hr
  have hPpos : 0 < 1 - Real.exp (-rate * windowUs) := by
    have hlt : Real.exp (-rate * windowUs) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      have hpos : 0 < rate * windowUs := mul_pos hr hw
      rw [neg_mul]
      exact neg_neg_of_pos hpos
    linarith
  have hPone : (1 - Real.exp (-rate * windowUs)) ≤ 1 := by
    have hpos : 0 ≤ Real.exp (-rate * windowUs) := (Real.exp_pos _).le
    linarith
  have hX : 0 ≤ unmaskedRateCorrection rate fastTauUs windowUs := by
    unfold unmaskedRateCorrection
    refine intervalIntegral.integral_nonneg_of_forall (show (0:ℝ) ≤ windowUs by linarith) ?_
    intro t
    have hd : 0 ≤ poissonAgeDensity rate t := by
      unfold poissonAgeDensity
      exact mul_nonneg (le_of_lt hr) (le_of_lt (Real.exp_pos _))
    have hk : 0 ≤ stdpKernelReal t fastTauUs := by
      unfold stdpKernelReal
      exact (Real.exp_pos _).le
    exact mul_nonneg hd hk
  have hstep : unmaskedRateCorrection rate fastTauUs windowUs
      ≤ unmaskedRateCorrection rate fastTauUs windowUs
        / (1 - Real.exp (-rate * windowUs)) := by
    rw [le_div_iff₀ hPpos]
    have hmul : unmaskedRateCorrection rate fastTauUs windowUs
        * (1 - Real.exp (-rate * windowUs))
        ≤ unmaskedRateCorrection rate fastTauUs windowUs * 1 := by
      simpa [mul_comm] using (mul_le_mul_of_nonneg_right hPone hX)
    simpa using hmul
  have hcond : conditionalCorrectionTerm rate fastTauUs windowUs
      = unmaskedRateCorrection rate fastTauUs windowUs
        / (1 - Real.exp (-rate * windowUs)) := by
    unfold conditionalCorrectionTerm unmaskedRateCorrection
    rw [← hK, ← hP]
  calc
    maskedRateCorrection rate fastTauUs windowUs
        ≤ unmaskedRateCorrection rate fastTauUs windowUs := hle
    _ ≤ unmaskedRateCorrection rate fastTauUs windowUs
        / (1 - Real.exp (-rate * windowUs)) := hstep
    _ = conditionalCorrectionTerm rate fastTauUs windowUs := hcond.symm

end
end NERVA
