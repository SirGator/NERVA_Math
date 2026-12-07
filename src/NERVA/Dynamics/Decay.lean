/-
# NERVA — Exponentielles Abklingen und der LIF-Schritt

Portiert `src/math/decay.rs` und die analytische Membranfortschreibung aus
`src/core/dynamics.rs` auf die reelle Ebene:

* `decayFactor` — `exp(-Δt/τ)`, der zeitliche Kern aller Spuren und STDP-Kernel.
* `decayToZero` — analytisches Abklingen einer Spur.
* `decayTowards` — der LIF-Schritt `eq + (v - eq)·exp(-Δt/τ)`.
* `distanceAttenuation` — räumliche Dämpfung `exp(-d/λ)`.

Die zentralen Sätze sind:

* `decayFactor_le_one` — Abklingfaktoren liegen in `(0,1]`.
* `decayTowards_fixed` — das Gleichgewicht ist ein Fixpunkt.
* `decayTowards_contract` — der Abstand zum Gleichgewicht schrumpft um den Faktor `exp(-Δt/τ)`.
* `decayTowards_split` — **Zeit-Splitting-Invarianz**: derselbe Zeitverlauf ergibt dasselbe
  Ergebnis, egal wie viele Zwischenereignisse dazwischen liegen. Das ist die
  mathematische Fassung der NERVA-Aussage „2 oder 200 Zwischenereignisse haben denselben
  Effekt" (`NERVA_SLICE_ARCHITECTURE.md`, Homeostase-Absatz).
-/
import Mathlib
import NERVA.Core.Basic

namespace NERVA

noncomputable section

/-! ## Zeitlicher Abklingfaktor -/

/-- `exp(-Δt/τ)` mit Δt in Mikrosekunden und τ in Mikrosekunden. Der Quotient ist
dimensionslos. Rust: `decay_factor(elapsed_us, tau_us)`. -/
def decayFactor (elapsedUs : ℕ) (tauUs : ℝ) : ℝ :=
  Real.exp (-((elapsedUs : ℝ)) / tauUs)

@[simp] theorem decayFactor_zero (tauUs : ℝ) : decayFactor 0 tauUs = 1 := by
  simp [decayFactor]

/-- Der Abklingfaktor ist immer positiv. -/
theorem decayFactor_pos (elapsedUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    0 < decayFactor elapsedUs tauUs := by
  exact Real.exp_pos _

/-- Der Abklingfaktor liegt höchstens bei `1`. -/
theorem decayFactor_le_one (elapsedUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    decayFactor elapsedUs tauUs ≤ 1 := by
  have h' : -((elapsedUs : ℝ)) / tauUs ≤ 0 := by
    rw [neg_div]
    have hq := div_nonneg (Nat.cast_nonneg elapsedUs) (le_of_lt h)
    exact neg_nonpos.mpr hq
  rw [decayFactor, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr h'

/-- Nach echtem Zeitverlauf ist der Faktor echt kleiner als `1`. -/
theorem decayFactor_lt_one {elapsedUs : ℕ} {tauUs : ℝ} (h : 0 < tauUs) (he : 0 < elapsedUs) :
    decayFactor elapsedUs tauUs < 1 := by
  have h' : -((elapsedUs : ℝ)) / tauUs < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos (Nat.cast_pos.mpr he) h)
  rw [decayFactor, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr h'

/-- Monotonie in der Zeit: mehr Zeit ⇒ weniger Rest. -/
theorem decayFactor_antitone {e₁ e₂ : ℕ} {tauUs : ℝ} (h : 0 < tauUs) (he : e₁ ≤ e₂) :
    decayFactor e₂ tauUs ≤ decayFactor e₁ tauUs := by
  have hcast : ((e₁ : ℕ) : ℝ) ≤ ((e₂ : ℕ) : ℝ) := by exact_mod_cast he
  have hdiv : -((e₂ : ℝ)) / tauUs ≤ -((e₁ : ℝ)) / tauUs := by
    rw [neg_div, neg_div]
    exact neg_le_neg ((div_le_div_iff_of_pos_right h).mpr hcast)
  rw [decayFactor, decayFactor]
  exact Real.exp_le_exp.mpr hdiv

/-- Monotonie in der Zeitkonstante: größere τ ⇒ mehr Rest. -/
theorem decayFactor_mono_tau {e : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (h : τ₁ ≤ τ₂) :
    decayFactor e τ₁ ≤ decayFactor e τ₂ := by
  by_cases he : e = 0
  · simp [he, decayFactor]
  · have hq : ((e:ℕ):ℝ) / τ₂ ≤ ((e:ℕ):ℝ) / τ₁ :=
      (div_le_div_iff_of_pos_left (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)) hτ₂ hτ₁).mpr h
    have hneg : -((e:ℝ)) / τ₁ ≤ -((e:ℝ)) / τ₂ := by
      rw [neg_div, neg_div]
      exact neg_le_neg hq
    rw [decayFactor, decayFactor]
    exact Real.exp_le_exp.mpr hneg

/-! ## Spuren und LIF-Schritt -/

/-- Analytisches Abklingen einer Spur gegen Null. Rust: `decay_to_zero`. -/
def decayToZero (value : ℝ) (elapsedUs : ℕ) (tauUs : ℝ) : ℝ :=
  value * decayFactor elapsedUs tauUs

/-- Analytischer LIF-Schritt: `eq + (v - eq)·exp(-Δt/τ)`. Rust: `decay_towards`. -/
def decayTowards (value equilibrium : ℝ) (elapsedUs : ℕ) (tauUs : ℝ) : ℝ :=
  equilibrium + (value - equilibrium) * decayFactor elapsedUs tauUs

/-- Das Gleichgewicht ist ein Fixpunkt des LIF-Schritts. -/
theorem decayTowards_fixed (equilibrium : ℝ) (elapsedUs : ℕ) (tauUs : ℝ) :
    decayTowards equilibrium equilibrium elapsedUs tauUs = equilibrium := by
  simp [decayTowards]

/-- Der Abstand zum Gleichgewicht schrumpft um den Faktor `exp(-Δt/τ)`. -/
theorem decayTowards_contract (value equilibrium : ℝ) (elapsedUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    |decayTowards value equilibrium elapsedUs tauUs - equilibrium|
      = decayFactor elapsedUs tauUs * |value - equilibrium| := by
  have hk : 0 ≤ decayFactor elapsedUs tauUs := (decayFactor_pos _ h).le
  rw [decayTowards, add_sub_cancel_left, abs_mul, abs_of_nonneg hk]
  ring

/-- Der Abstand zum Gleichgewicht wächst nie. -/
theorem decayTowards_le (value equilibrium : ℝ) (elapsedUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    |decayTowards value equilibrium elapsedUs tauUs - equilibrium| ≤ |value - equilibrium| := by
  rw [decayTowards_contract value equilibrium elapsedUs h]
  exact mul_le_of_le_one_left (abs_nonneg _) (decayFactor_le_one _ h)

/-! ## Zeit-Splitting-Invarianz -/

/-- Abklingfaktoren multiplizieren sich bei additiver Zeit. -/
theorem decayFactor_add (e₁ e₂ : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    decayFactor (e₁ + e₂) tauUs = decayFactor e₁ tauUs * decayFactor e₂ tauUs := by
  have hsplit : -(((e₁ + e₂ : ℕ) : ℝ)) / tauUs
      = -(((e₁ : ℕ) : ℝ)) / tauUs + -(((e₂ : ℕ) : ℝ)) / tauUs := by
    push_cast
    rw [neg_div]
    field_simp
    ring
  rw [decayFactor, decayFactor, decayFactor, hsplit, Real.exp_add]

/-- **Zeit-Splitting-Invarianz.** Ein LIF-Schritt über die Gesamtdauer `e₁ + e₂` ist
identisch zu zwei aufeinanderfolgenden Schritten. Damit hängt die Wirkung einer
Wartungs- oder Lernregel nur von der verstrichenen Simulationszeit ab, nicht von der
Zahl der Zwischenereignisse. -/
theorem decayTowards_split (value equilibrium : ℝ) (e₁ e₂ : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    decayTowards (decayTowards value equilibrium e₁ tauUs) equilibrium e₂ tauUs
      = decayTowards value equilibrium (e₁ + e₂) tauUs := by
  rw [decayTowards, decayTowards, decayTowards, decayFactor_add e₁ e₂ h]
  ring

/-! ## Räumliche Dämpfung -/

/-- Räumliche Dämpfung `exp(-d/λ)`. Rust: `distance_attenuation`. -/
def distanceAttenuation (distance decayLength : ℝ) : ℝ :=
  Real.exp (-distance / decayLength)

/-- Die Dämpfung liegt in `(0,1]`. -/
theorem distanceAttenuation_mem (distance decayLength : ℝ) (hd : 0 ≤ distance)
    (h : 0 < decayLength) :
    0 < distanceAttenuation distance decayLength
      ∧ distanceAttenuation distance decayLength ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  have h' : -distance / decayLength ≤ 0 := by
    rw [div_le_iff₀ h]
    simp
    linarith
  rw [distanceAttenuation, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr h'

/-- Bei Abstand `0` ist die Dämpfung `1`. -/
theorem distanceAttenuation_zero (decayLength : ℝ) (h : 0 < decayLength) :
    distanceAttenuation 0 decayLength = 1 := by
  simp [distanceAttenuation, h.ne']

/-- Die Dämpfung ist genau dann `1`, wenn der Abstand `0` ist. -/
theorem distanceAttenuation_eq_one_iff (distance decayLength : ℝ) (h : 0 < decayLength) :
    distanceAttenuation distance decayLength = 1 ↔ distance = 0 := by
  constructor
  · intro h'
    have hexp : Real.exp (-distance / decayLength) = Real.exp 0 := by
      simpa [distanceAttenuation] using h'
    have hz : -distance / decayLength = 0 := Real.exp_injective hexp
    have hz' : -distance = 0 * decayLength := (div_eq_iff h.ne').mp hz
    simpa using hz'
  · rintro rfl
    exact distanceAttenuation_zero decayLength h

/-- Die Dämpfung ist monoton fallend im Abstand. -/
theorem distanceAttenuation_antitone {d₁ d₂ decayLength : ℝ} (h2 : d₁ ≤ d₂)
    (h : 0 < decayLength) :
    distanceAttenuation d₂ decayLength ≤ distanceAttenuation d₁ decayLength := by
  have hdiv : -d₂ / decayLength ≤ -d₁ / decayLength := by
    rw [neg_div, neg_div]
    exact neg_le_neg ((div_le_div_iff_of_pos_right h).mpr h2)
  rw [distanceAttenuation, distanceAttenuation]
  exact Real.exp_le_exp.mpr hdiv

end
end NERVA
