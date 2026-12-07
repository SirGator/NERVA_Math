/-
# NERVA — Neuronendynamik (LIF, effektive Schwelle, Refraktärzeit)

Portiert `src/core/dynamics.rs`:

* `lifEquilibrium` — Gleichgewichtspotential `V_rest + I·τ_m` (analytisch statt numerisch).
* `lifAdvance` — analytische Membranfortschreibung zwischen zwei Ereignissen.
* `effectiveThreshold` — `θ_base + T` (Schwellenadaptation).
* `willFire` / `applySpike` — Feuerrregel, Reset und Refraktärzeit.

Die zentralen Sätze sind:

* `lifAdvance_fixed` — das Gleichgewicht ist ein Fixpunkt.
* `lifAdvance_split` — Zeit-Splitting-Invarianz (kein Effekt der Ereigniszahl).
* `lifAdvance_between` — das Potential bewegt sich monoton auf das Gleichgewicht zu.
* `willFire_refractory_false` — während der Refraktärzeit wird nicht gefeuert.
* `applySpike_refractory` — nach einem Spike ist die Zelle für `refractory_us` gesperrt.
* `lifPotentialAt_crossing` — für konstante Treibung ist der berechnete
  Überschreitungszeitpunkt exakt.
-/
import Mathlib
import NERVA.Core.Basic
import NERVA.Dynamics.Decay

namespace NERVA

noncomputable section

/-! ## Parameter und Zustand -/

/-- Parameter eines LIF-Neurons. Rust: `NeuronConfig` / `NeuronDynamicsParams`. -/
structure LifParams where
  /-- Ruhepotential `V_rest` (mV). -/
  resting : ℝ
  /-- Basisschwelle `θ` (mV). -/
  threshold : ℝ
  /-- Resetpotential (mV). -/
  reset : ℝ
  /-- Membranzeitkonstante `τ_m` (µs). -/
  tauMUs : ℝ
  /-- Refraktärzeit (µs). -/
  refractoryUs : ℕ
  /-- `θ > V_rest`. -/
  threshold_gt_resting : resting < threshold
  /-- `V_reset < θ`. -/
  reset_lt_threshold : reset < threshold
  /-- `τ_m > 0`. -/
  tauM_pos : 0 < tauMUs

namespace LifParams

/-- Standardparameter aus `src/config/runtime.rs`. -/
def standard : LifParams :=
  ⟨-65, -50, -70, 20000, 2000, by norm_num, by norm_num, by norm_num⟩

end LifParams

/-- Der lokale Zustand eines Neurons. Rust: `NeuronDynamicsState`. -/
structure NeuronState where
  /-- Membranpotential (mV). -/
  potential : ℝ
  /-- Schwellenadaptation `T`. -/
  thresholdAdaptation : ℝ
  /-- Ende der Refraktärzeit. -/
  refractoryUntil : SimTime
  /-- Burst-Antrieb. -/
  burstDrive : ℝ
  /-- Adaptations-Antrieb. -/
  adaptationDrive : ℝ
  /-- Rebound-Antrieb. -/
  reboundDrive : ℝ
  /-- Feuerspur. -/
  activityTrace : ℝ
  /-- Eingangsspur. -/
  inputTrace : ℝ

/-- Ruhezustand eines Neurons. -/
def NeuronState.rest (p : LifParams) : NeuronState :=
  { potential := p.resting
    thresholdAdaptation := 0
    refractoryUntil := 0
    burstDrive := 0
    adaptationDrive := 0
    reboundDrive := 0
    activityTrace := 0
    inputTrace := 0 }

/-! ## Gleichgewicht und Membranfortschreibung -/

/-- Gleichgewichtspotential bei konstantem intrinsischem Strom `I` (mV/s):
`V_rest + I·τ_m`. Rust: `constant_intrinsic_equilibrium`. -/
def lifEquilibrium (p : LifParams) (intrinsicCurrent : ℝ) : ℝ :=
  p.resting + intrinsicCurrent * (p.tauMUs / 1_000_000)

/-- Analytische Membranfortschreibung um `dtUs` Mikrosekunden. -/
def lifAdvance (p : LifParams) (intrinsicCurrent potential : ℝ) (dtUs : ℕ) : ℝ :=
  decayTowards potential (lifEquilibrium p intrinsicCurrent) dtUs p.tauMUs

/-- Das Gleichgewichtspotential ist ein Fixpunkt der Fortschreibung. -/
theorem lifAdvance_fixed (p : LifParams) (c : ℝ) (dtUs : ℕ) :
    lifAdvance p c (lifEquilibrium p c) dtUs = lifEquilibrium p c :=
  decayTowards_fixed _ _ _

/-- **Zeit-Splitting-Invarianz**: die Membranfortschreibung hängt nur von der verstrichenen
Simulationszeit ab, nicht von der Zahl der Zwischenereignisse. -/
theorem lifAdvance_split (p : LifParams) (c v : ℝ) (e₁ e₂ : ℕ) :
    lifAdvance p c (lifAdvance p c v e₁) e₂ = lifAdvance p c v (e₁ + e₂) :=
  decayTowards_split v _ e₁ e₂ p.tauM_pos

/-- Das Potential bleibt zwischen Startwert und Gleichgewicht. -/
theorem lifAdvance_between (p : LifParams) (c v : ℝ) (dtUs : ℕ) :
    Min.min (lifEquilibrium p c) v ≤ lifAdvance p c v dtUs
      ∧ lifAdvance p c v dtUs ≤ Max.max (lifEquilibrium p c) v := by
  have hk0 : 0 < decayFactor dtUs p.tauMUs := decayFactor_pos _ p.tauM_pos
  have hk1 : decayFactor dtUs p.tauMUs ≤ 1 := decayFactor_le_one _ p.tauM_pos
  set eq := lifEquilibrium p c with heq
  rw [lifAdvance, decayTowards]
  by_cases hv : eq ≤ v
  · have hnum : 0 ≤ v - eq := sub_nonneg.mpr hv
    rw [show Min.min eq v = eq by rw [min_eq_left hv],
        show Max.max eq v = v by rw [max_eq_right hv]]
    constructor <;> nlinarith
  · have hnum : v - eq ≤ 0 := sub_nonpos.mpr (le_of_not_ge hv)
    rw [show Min.min eq v = v by rw [min_eq_right (le_of_not_ge hv)],
        show Max.max eq v = eq by rw [max_eq_left (le_of_not_ge hv)]]
    constructor <;> nlinarith

/-- Die Membranfortschreibung ist monoton im Startpotential. -/
theorem lifAdvance_mono (p : LifParams) (c : ℝ) {v₁ v₂ : ℝ} (dtUs : ℕ) (h : v₁ ≤ v₂) :
    lifAdvance p c v₁ dtUs ≤ lifAdvance p c v₂ dtUs := by
  have hk : 0 ≤ decayFactor dtUs p.tauMUs := (decayFactor_pos _ p.tauM_pos).le
  simp only [lifAdvance, decayTowards]
  have hsub : v₁ - lifEquilibrium p c ≤ v₂ - lifEquilibrium p c := by linarith
  simpa [add_comm] using
    (add_le_add_left (mul_le_mul_of_nonneg_right hsub hk) (lifEquilibrium p c))

/-! ## Schwelle und Feuern -/

/-- Die effektive Schwelle ist `θ_base + T`. Rust: `NeuronDynamicsState::threshold`. -/
def effectiveThreshold (p : LifParams) (s : NeuronState) : ℝ :=
  p.threshold + s.thresholdAdaptation

/-- Die Zelle befindet sich in der Refraktärzeit. Rust: `is_refractory_at`. -/
def isRefractory (s : NeuronState) (now : SimTime) : Prop := now < s.refractoryUntil

/-- Feuerrregel: nicht in der Refraktärzeit und Potential nach Eingabe über der
effektiven Schwelle. Rust: `integrate_input_with_components`. -/
def willFire (p : LifParams) (s : NeuronState) (now : SimTime) (input : ℝ) : Prop :=
  ¬ isRefractory s now ∧ effectiveThreshold p s ≤ s.potential + input

/-- Während der Refraktärzeit wird nicht gefeuert. -/
theorem willFire_refractory_false {p : LifParams} {s : NeuronState} {now : SimTime} {input : ℝ}
    (h : isRefractory s now) : ¬ willFire p s now input := by
  unfold willFire
  intro hw
  have h' : now < s.refractoryUntil := by simpa [isRefractory] using h
  have hw' : ¬ (now < s.refractoryUntil) := by simpa [isRefractory] using hw.1
  exact absurd h' hw'

/-- Feuern setzt das Potential über die Schwelle voraus. -/
theorem willFire_threshold {p : LifParams} {s : NeuronState} {now : SimTime} {input : ℝ}
    (h : willFire p s now input) :
    effectiveThreshold p s ≤ s.potential + input := h.2

/-- Zustand nach einem Spike: Reset, Refraktärzeit und lokale Antriebe.
Rust: `integrate_input_with_components` (Feuerpfad). -/
def applySpike (p : LifParams) (s : NeuronState) (now : SimTime) : NeuronState :=
  { s with
    potential := p.reset
    refractoryUntil := now + p.refractoryUs
    burstDrive := s.burstDrive
    adaptationDrive := s.adaptationDrive
    reboundDrive := s.reboundDrive }

/-- Nach einem Spike ist die Zelle für `refractory_us` gesperrt. -/
theorem applySpike_refractory (p : LifParams) (s : NeuronState) (now : SimTime)
    (h : 0 < p.refractoryUs) : isRefractory (applySpike p s now) now := by
  rw [isRefractory, applySpike]
  exact Nat.lt_add_of_pos_right h

/-- Während der Refraktärzeit feuert die Zelle nicht mehr. -/
theorem applySpike_no_refire (p : LifParams) (s : NeuronState) (now : SimTime)
    (h : 0 < p.refractoryUs) (input : ℝ) : ¬ willFire p (applySpike p s now) now input := by
  exact willFire_refractory_false (applySpike_refractory p s now h)

/-- Nach einem Spike liegt das Potential unter der effektiven Schwelle (sofern die
Schwellenadaptation nicht negativ ist). -/
theorem applySpike_below_threshold (p : LifParams) (s : NeuronState) (now : SimTime)
    (hT : 0 ≤ s.thresholdAdaptation) :
    p.reset < effectiveThreshold p (applySpike p s now) := by
  have h1 : p.reset < p.threshold := p.reset_lt_threshold
  have h2 : p.threshold ≤ p.threshold + s.thresholdAdaptation :=
    le_add_of_nonneg_right hT
  have : p.reset < p.threshold + s.thresholdAdaptation := lt_of_lt_of_le h1 h2
  simpa [effectiveThreshold, applySpike] using this

/-! ## Kontinuierliches Potential und Schwellenüberschreitung -/

/-- Kontinuierliches Membranpotential zur Zeit `t` (µs) bei konstanter Treibung. -/
def lifPotentialAt (p : LifParams) (c v t : ℝ) : ℝ :=
  let eq := lifEquilibrium p c
  eq + (v - eq) * Real.exp (-t / p.tauMUs)

theorem lifPotentialAt_crossing {p : LifParams} {c v θ : ℝ}
    (heq : lifEquilibrium p c < θ) (hv : θ < v) :
    lifPotentialAt p c v
        (p.tauMUs * Real.log ((v - lifEquilibrium p c) / (θ - lifEquilibrium p c)))
      = θ := by
  let R : ℝ := (v - lifEquilibrium p c) / (θ - lifEquilibrium p c)
  have hnum : 0 < v - lifEquilibrium p c := by linarith
  have hden : 0 < θ - lifEquilibrium p c := by linarith
  have hratio : 0 < R := by dsimp [R]; exact div_pos hnum hden
  have hτ : p.tauMUs ≠ 0 := p.tauM_pos.ne'
  have hstep : -(p.tauMUs * Real.log R) / p.tauMUs = -Real.log R := by
    rw [div_eq_mul_inv]
    calc -(p.tauMUs * Real.log R) * p.tauMUs⁻¹
        = -(Real.log R * (p.tauMUs * p.tauMUs⁻¹)) := by ring
      _ = -(Real.log R * 1) := by rw [mul_inv_cancel₀ hτ]
      _ = -Real.log R := by rw [mul_one]
  have hexp : Real.exp (-(p.tauMUs * Real.log R) / p.tauMUs)
      = (θ - lifEquilibrium p c) / (v - lifEquilibrium p c) := by
    rw [hstep, Real.exp_neg, Real.exp_log hratio]
    exact inv_div _ _
  have hR : R = (v - lifEquilibrium p c) / (θ - lifEquilibrium p c) := rfl
  simp only [lifPotentialAt]
  rw [← hR, hexp]
  field_simp
  ring

end
end NERVA
