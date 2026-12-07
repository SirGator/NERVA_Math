/-
# NERVA — Synapsenlokale Nutzbarkeit (Utility) und analytische Kreuzungszeit

Portiert `src/learning/utility.rs`, `src/core/synapse.rs` (`update_utility`,
`utility_at`) und `src/development/pruning.rs` (`below_threshold_crossing`):

* `utilityAt` — `U(t) = U(t₀)·exp(-(t-t₀)/τ_U)`.
* `utilityUpdate` — EMA auf dem abgeklungenen Wert: `U' = (1-η)·U(t) + η·u`.
* `crossingTime` — die analytische Zeit, an der die Nutzbarkeit die Schwelle
  unterschreitet: `t₀ + τ_U·ln(U(t₀)/θ)`.

Die zentralen Sätze sind:

* `utilityAt_le` — die Nutzbarkeit nimmt monoton ab.
* `utilityUpdate_le_of_sample_le` — eine Probe, die den aktuellen Wert nicht übersteigt,
  erhöht die Nutzbarkeit nicht.
* `utilityUpdate_eta_zero`, `utilityUpdate_eta_one` — die beiden Randfälle der Glättung.
* `utilityAt_crossing` — **die analytische Kreuzungszeit von NERVA ist exakt**: zur
  berechneten Zeit ist die Nutzbarkeit genau die Schwelle.
-/
import Mathlib
import NERVA.Core.Basic
import NERVA.Dynamics.Decay

namespace NERVA

noncomputable section

/-! ## Nutzbarkeitsgedächtnis -/

/-- Die abgeklungene Nutzbarkeit zum Zeitpunkt `now`:
`U(t) = U(t₀)·exp(-(t-t₀)/τ_U)`. Rust: `Synapse::utility_at`. -/
def utilityAt (u0 : ℝ) (elapsedUs : ℕ) (tauUs : ℝ) : ℝ :=
  decayToZero u0 elapsedUs tauUs

/-- Die Nutzbarkeit zur *kontinuierlichen* Zeit (für die Kreuzungszeitrechnung). -/
def utilityAtReal (u0 elapsedUs tauUs : ℝ) : ℝ := u0 * Real.exp (-elapsedUs / tauUs)

/-- Glättung der Nutzbarkeit bei einem Evidenzereignis:
`U' = (1-η)·U(t) + η·u`. Rust: `Synapse::update_utility`. -/
def utilityUpdate (u0 eta sample : ℝ) (elapsedUs : ℕ) (tauUs : ℝ) : ℝ :=
  (1 - eta) * utilityAt u0 elapsedUs tauUs + eta * sample

/-- Die Nutzbarkeit bleibt nichtnegativ, wenn sie es war. -/
theorem utilityAt_nonneg {u0 : ℝ} (hu : 0 ≤ u0) (elapsedUs : ℕ) {tauUs : ℝ} (ht : 0 < tauUs) :
    0 ≤ utilityAt u0 elapsedUs tauUs := by
  unfold utilityAt decayToZero
  exact mul_nonneg hu (decayFactor_pos _ ht).le

/-- Die Nutzbarkeit nimmt nie zu. -/
theorem utilityAt_le {u0 : ℝ} (hu : 0 ≤ u0) (elapsedUs : ℕ) {tauUs : ℝ} (ht : 0 < tauUs) :
    utilityAt u0 elapsedUs tauUs ≤ u0 := by
  unfold utilityAt decayToZero
  have hk : decayFactor elapsedUs tauUs ≤ 1 := decayFactor_le_one _ ht
  have := mul_le_mul_of_nonneg_left hk hu
  simpa using this

/-- Bei `η = 0` bleibt die Nutzbarkeit unverändert (nur der Zerfall wirkt). -/
theorem utilityUpdate_eta_zero (u0 sample : ℝ) (elapsedUs : ℕ) (tauUs : ℝ) :
    utilityUpdate u0 0 sample elapsedUs tauUs = utilityAt u0 elapsedUs tauUs := by
  simp [utilityUpdate]

/-- Bei `η = 1` übernimmt die Nutzbarkeit die Probe vollständig. -/
theorem utilityUpdate_eta_one (u0 sample : ℝ) (elapsedUs : ℕ) (tauUs : ℝ) :
    utilityUpdate u0 1 sample elapsedUs tauUs = sample := by
  simp [utilityUpdate]

/-- **Eine Probe, die den aktuellen Wert nicht übersteigt, erhöht die Nutzbarkeit
nicht.** Rust-Invariant: die Nutzbarkeit ist ein gedämpftes Gedächtnis. -/
theorem utilityUpdate_le_of_sample_le {u0 eta sample : ℝ} (elapsedUs : ℕ) {tauUs : ℝ}
    (ht : 0 < tauUs) (hu : 0 ≤ u0) (heta : 0 ≤ eta) (heta1 : eta ≤ 1)
    (hs : sample ≤ u0) :
    utilityUpdate u0 eta sample elapsedUs tauUs ≤ u0 := by
  have hd : utilityAt u0 elapsedUs tauUs ≤ u0 := utilityAt_le hu elapsedUs ht
  have hd0 : 0 ≤ utilityAt u0 elapsedUs tauUs := utilityAt_nonneg hu elapsedUs ht
  have h1 : (1 - eta) * utilityAt u0 elapsedUs tauUs ≤ (1 - eta) * u0 := by
    exact mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr heta1)
  have h2 : eta * sample ≤ eta * u0 := mul_le_mul_of_nonneg_left hs heta
  unfold utilityUpdate
  linarith

/-! ## Analytische Kreuzungszeit -/

/-- Die Zeit, nach der die Nutzbarkeit von `u0` die Schwelle `threshold`
unterschreitet (relative zum Zeitpunkt der letzten Evidenz).
Rust: `pruning::below_threshold_crossing`. -/
def crossingTime (u0 threshold tauUs : ℝ) : ℝ :=
  tauUs * Real.log (u0 / threshold)

/-- **Die analytische Kreuzungszeit von NERVA ist exakt.** Zum Zeitpunkt
`t₀ + τ_U·ln(U(t₀)/θ)` ist die Nutzbarkeit genau die Schwelle `θ`. -/
theorem utilityAtReal_crossing {u0 threshold tauUs : ℝ} (ht0 : threshold < u0)
    (ht : 0 < threshold) (hτ : 0 < tauUs) :
    utilityAtReal u0 (crossingTime u0 threshold tauUs) tauUs = threshold := by
  have hu : 0 < u0 := lt_trans ht ht0
  have hr : 0 < u0 / threshold := div_pos hu ht
  have hr1 : 1 < u0 / threshold := (lt_div_iff₀ ht).mpr (by linarith)
  unfold utilityAtReal crossingTime
  have hstep : -(tauUs * Real.log (u0 / threshold)) / tauUs
      = -Real.log (u0 / threshold) := by
    have hτ' : tauUs ≠ 0 := hτ.ne'
    rw [div_eq_mul_inv]
    calc -(tauUs * Real.log (u0 / threshold)) * tauUs⁻¹
        = -(Real.log (u0 / threshold) * (tauUs * tauUs⁻¹)) := by ring
      _ = -(Real.log (u0 / threshold) * 1) := by rw [mul_inv_cancel₀ hτ']
      _ = -Real.log (u0 / threshold) := by rw [mul_one]
  rw [hstep, Real.exp_neg, Real.exp_log hr]
  field_simp

/-- Die Kreuzungszeit liegt **nach** dem Zeitpunkt der Evidenz, wenn die Nutzbarkeit
dort über der Schwelle lag. -/
theorem crossingTime_pos {u0 threshold tauUs : ℝ} (ht0 : threshold < u0)
    (ht : 0 < threshold) (hτ : 0 < tauUs) : 0 < crossingTime u0 threshold tauUs := by
  unfold crossingTime
  have hr1 : 1 < u0 / threshold := (lt_div_iff₀ ht).mpr (by linarith)
  have : 0 < Real.log (u0 / threshold) := Real.log_pos hr1
  exact mul_pos hτ this

/-- Liegt die Nutzbarkeit bereits unter der Schwelle, ist die Kreuzungszeit nicht
später als der Beobachtungszeitpunkt (Rust: Rückgabe von `t₀`). -/
theorem crossingTime_nonpos_of_le {u0 threshold tauUs : ℝ} (hu0 : 0 ≤ u0) (ht0 : u0 ≤ threshold)
    (ht : 0 < threshold) (hτ : 0 < tauUs) : crossingTime u0 threshold tauUs ≤ 0 := by
  unfold crossingTime
  by_cases hu : 0 < u0
  · have hle : u0 / threshold ≤ 1 := by
      exact (div_le_iff₀ ht).mpr (by simpa using ht0)
    have hpos : 0 < u0 / threshold := div_pos hu ht
    exact mul_nonpos_of_nonneg_of_nonpos hτ.le (Real.log_nonpos hpos.le hle)
  · have hu0' : u0 = 0 := by linarith
    subst hu0'
    simp [Real.log_zero]

end
end NERVA
