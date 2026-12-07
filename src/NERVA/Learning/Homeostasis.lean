/-
# NERVA — Lokale Homöostase (zellulär und strukturell)

Portiert `src/learning/homeostasis.rs`:

* `smoothGate` — das stetige Gate, mit dem die Wartung um ihre Ziele herum geglättet
  wird.
* `intrinsicRateAdequateInput` / `intrinsicRateMissingInput` / `intrinsicRate` — die
  Änderungsraten des intrinsischen Stromes (pro Sekunde).
* `maintainIntrinsic` / `maintainStructural` — die Wartungsaktualisierung mit
  Klemmung in das erlaubte Intervall.

Die zentralen Sätze sind:

* `maintainIntrinsic_mem`, `maintainStructural_mem` — die Klemmung erhält die
  Grenzenwerte.
* `clamp_split_same_sign` — Projektionslemma hinter der Schrittunabhängigkeit.
* `maintainIntrinsic_split`, `maintainStructural_split` — **Schrittunabhängigkeit** bei
  eingefrorenen lokalen Schätzungen.
* `smoothGate_mono`, `smoothGate_mem`, `continuous_smoothGate` — Eigenschaften des
  geglätteten Übergangs am Feuerratenziel.
* `penalty_grows_continuously` — **der Mangel der früheren Regel ist behoben**: die
  Abschwächung wächst stetig mit dem Feuerüberschuss und springt am Ziel nicht mehr.

Der Schalter am *Eingangsziel* bleibt bewusst hart: „Eingang reicht" und „Eingang
fehlt" sind zwei verschiedene Diagnosen (Erregbarkeit gegen Konnektivität) und werden
im Projekt ausdrücklich unterschieden.
-/
import Mathlib
import NERVA.Core.Basic
import NERVA.Dynamics.Decay

namespace NERVA

noncomputable section

/-! ## Parameter -/

/-- Parameter der lokalen Homöostase. Rust: `HomeostasisConfig`. -/
structure HomeostasisParams where
  /-- Ziel Feuerrate. -/
  targetRate : ℝ
  /-- Ziel Eingangsrate. -/
  targetInput : ℝ
  /-- Anpassungsrate des intrinsischen Stromes. -/
  kIntrinsic : ℝ
  /-- Anpassungsrate des strukturellen Antriebs. -/
  kStructural : ℝ
  /-- Untere Grenze des intrinsischen Stromes. -/
  minIntrinsic : ℝ
  /-- Obere Grenze des intrinsischen Stromes. -/
  maxIntrinsic : ℝ
  /-- Untere Grenze des strukturellen Antriebs. -/
  minStructural : ℝ
  /-- Obere Grenze des strukturellen Antriebs. -/
  maxStructural : ℝ
  /-- Halbe Breite des Glättungsbandes um die lokalen Ziele. -/
  transitionWidth : ℝ
  /-- Die Grenzen des intrinsischen Stromes sind geordnet. -/
  minIntrinsic_le_max : minIntrinsic ≤ maxIntrinsic
  /-- Die Grenzen des strukturellen Antriebs sind geordnet. -/
  minStructural_le_max : minStructural ≤ maxStructural

namespace HomeostasisParams

/-- Standardparameter aus `src/config/learning.rs` (`HomeostasisConfig::default`). -/
def standard : HomeostasisParams :=
  ⟨5.0, 1.0, 0.001, 0.01, -1000.0, 1000.0, 0.0, 1000.0, 1.0, by norm_num, by norm_num⟩

end HomeostasisParams

/-! ## Die Wartungsregel -/

/-- Das stetige Gate der Wartung für eine positive Bandbreite: `0` für einen nicht
positiven Fehler, `1` ab der Bandbreite, dazwischen linear.
Rust: `learning::homeostasis::smooth_gate`. -/
def smoothGate (width error : ℝ) : ℝ := Max.max 0 (Min.min 1 (error / width))

/-- Das Gate der Regel. Eine Breite von `0` stellt den früheren harten Schalter
wieder her. Rust: `learning::homeostasis::smooth_gate`. -/
def smoothGateRule (width error : ℝ) : ℝ :=
  if width ≤ 0 then (if error > 0 then 1 else 0) else smoothGate width error

/-- Die Wartungsrate im Zweig „der Eingang reicht": der Fehler der Feuerrate ist ein
Problem der lokalen Erregbarkeit. Rust: der erste Zweig von `maintain`. -/
def intrinsicRateAdequateInput (p : HomeostasisParams) (firingAvg inputAvg : ℝ) : ℝ :=
  -p.kIntrinsic * (firingAvg - p.targetRate)

/-- Die Wartungsrate im Zweig „der Eingang fehlt": die Zelle feuert trotz fehlender
Anregung und wird abgeschwächt. Die Abschwächung wächst **stetig** mit dem
Feuerüberschuss. Rust: der zweite Zweig von `maintain`. -/
def intrinsicRateMissingInput (p : HomeostasisParams) (firingAvg inputAvg : ℝ) : ℝ :=
  let firingError := firingAvg - p.targetRate
  let missingInput := p.targetInput - inputAvg
  let gate := smoothGateRule p.transitionWidth firingError
  p.kIntrinsic * (-(Max.max 0 firingError + missingInput * gate))

/-- Änderungsrate des intrinsischen Stromes (pro Sekunde).

Der Schalter am Eingangsziel bleibt bewusst hart: „Eingang reicht" und „Eingang fehlt"
sind zwei verschiedene Diagnosen. Der Schalter am Feuerratenziel ist geglättet.
Rust: `LocalHomeostasis::maintain`. -/
def intrinsicRate (p : HomeostasisParams) (firingAvg inputAvg : ℝ) : ℝ :=
  if inputAvg ≥ p.targetInput then intrinsicRateAdequateInput p firingAvg inputAvg
  else intrinsicRateMissingInput p firingAvg inputAvg

/-- Änderungsrate des strukturellen Antriebs (pro Sekunde). In beiden Zweigen der
Regel gilt `S += k_S·(i* - ĩ)·Δt`. -/
def structuralRate (p : HomeostasisParams) (inputAvg : ℝ) : ℝ :=
  p.kStructural * (p.targetInput - inputAvg)

/-- Eine Wartungsaktualisierung. -/
def maintainIntrinsic (p : HomeostasisParams) (i firingAvg inputAvg : ℝ) (dtSeconds : ℝ) : ℝ :=
  max p.minIntrinsic
    (min p.maxIntrinsic (i + intrinsicRate p firingAvg inputAvg * dtSeconds))

/-- Eine Wartungsaktualisierung des strukturellen Antriebs. -/
def maintainStructural (p : HomeostasisParams) (s inputAvg : ℝ) (dtSeconds : ℝ) : ℝ :=
  max p.minStructural
    (min p.maxStructural (s + structuralRate p inputAvg * dtSeconds))

/-- Der intrinsische Strom bleibt in seinem Intervall. -/
theorem maintainIntrinsic_mem (p : HomeostasisParams) (i firingAvg inputAvg dt : ℝ) :
    p.minIntrinsic ≤ maintainIntrinsic p i firingAvg inputAvg dt
      ∧ maintainIntrinsic p i firingAvg inputAvg dt ≤ p.maxIntrinsic := by
  unfold maintainIntrinsic
  constructor
  · exact le_max_left _ _
  · exact max_le p.minIntrinsic_le_max
      (min_le_left p.maxIntrinsic (i + intrinsicRate p firingAvg inputAvg * dt))

/-- Der strukturelle Antrieb bleibt in seinem Intervall. -/
theorem maintainStructural_mem (p : HomeostasisParams) (s inputAvg dt : ℝ) :
    p.minStructural ≤ maintainStructural p s inputAvg dt
      ∧ maintainStructural p s inputAvg dt ≤ p.maxStructural := by
  unfold maintainStructural
  constructor
  · exact le_max_left _ _
  · exact max_le p.minStructural_le_max
      (min_le_left p.maxStructural (s + structuralRate p inputAvg * dt))

/-! ## Schrittunabhängigkeit -/

/-- **Projektionslemma.** Für `x` im Intervall und gleichgerichtete Schritte gilt
`P(P(x + c₁) + c₂) = P(x + c₁ + c₂)`, wobei `P` die Klemmung auf das Intervall ist. -/
theorem clamp_split_same_sign (lo hi : ℝ) (hlo : lo ≤ hi) {x c₁ c₂ : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (hc : 0 ≤ c₁) (hc2 : 0 ≤ c₂) :
    max lo (min hi (max lo (min hi (x + c₁)) + c₂))
      = max lo (min hi ((x + c₁) + c₂)) := by
  by_cases hup : x + c₁ ≤ hi
  · have hmid : lo ≤ x + c₁ := by linarith
    have e1 : min hi (x + c₁) = x + c₁ := min_eq_right hup
    have e2 : max lo (x + c₁) = x + c₁ := max_eq_right hmid
    rw [e1, e2]
  · have hgt : hi < x + c₁ := by linarith
    have e1 : min hi (x + c₁) = hi := min_eq_left (le_of_lt hgt)
    have e2 : max lo hi = hi := max_eq_right hlo
    rw [e1, e2]
    have hge : hi ≤ hi + c₂ := by linarith
    have hgt2 : hi < (x + c₁) + c₂ := by linarith
    rw [min_eq_left hge, max_eq_right hlo, min_eq_left (le_of_lt hgt2), max_eq_right hlo]

/-- **Schrittunabhängigkeit der Homöostase.** Bei eingefrorenen lokalen Schätzungen
(und damit gleichgerichteten Raten) ist die Wartung über `Δt₁ + Δt₂` gleichwertig zu
zwei Wartungen über `Δt₁` und `Δt₂`. Damit hängt die Wirkung der Wartung nur von der
verstrichenen Simulationszeit ab, nicht von der Zahl der Zwischenereignisse. -/
theorem maintainIntrinsic_split (p : HomeostasisParams) (i firingAvg inputAvg : ℝ)
    (dt₁ dt₂ : ℝ) (hi : 0 ≤ dt₁) (hi2 : 0 ≤ dt₂)
    (hrate : 0 ≤ intrinsicRate p firingAvg inputAvg)
    (hin : p.minIntrinsic ≤ i ∧ i ≤ p.maxIntrinsic) :
    maintainIntrinsic p (maintainIntrinsic p i firingAvg inputAvg dt₁) firingAvg inputAvg dt₂
      = maintainIntrinsic p i firingAvg inputAvg (dt₁ + dt₂) := by
  have h := clamp_split_same_sign p.minIntrinsic p.maxIntrinsic
    (x := i) (c₁ := intrinsicRate p firingAvg inputAvg * dt₁)
    (c₂ := intrinsicRate p firingAvg inputAvg * dt₂) p.minIntrinsic_le_max hin
    (mul_nonneg hrate hi) (mul_nonneg hrate hi2)
  have hmul : i + intrinsicRate p firingAvg inputAvg * dt₁
      + intrinsicRate p firingAvg inputAvg * dt₂
      = i + intrinsicRate p firingAvg inputAvg * (dt₁ + dt₂) := by ring
  rw [hmul] at h
  simpa [maintainIntrinsic] using h

/-- Für den strukturellen Antrieb gilt dieselbe Schrittunabhängigkeit (die Rate hängt
nur vom Eingang ab). -/
theorem maintainStructural_split (p : HomeostasisParams) (s inputAvg : ℝ)
    (dt₁ dt₂ : ℝ) (hi : 0 ≤ dt₁) (hi2 : 0 ≤ dt₂) (hrate : 0 ≤ structuralRate p inputAvg)
    (hin : p.minStructural ≤ s ∧ s ≤ p.maxStructural) :
    maintainStructural p (maintainStructural p s inputAvg dt₁) inputAvg dt₂
      = maintainStructural p s inputAvg (dt₁ + dt₂) := by
  have h := clamp_split_same_sign p.minStructural p.maxStructural
    (x := s) (c₁ := structuralRate p inputAvg * dt₁) (c₂ := structuralRate p inputAvg * dt₂)
    p.minStructural_le_max hin (mul_nonneg hrate hi) (mul_nonneg hrate hi2)
  have hmul : s + structuralRate p inputAvg * dt₁ + structuralRate p inputAvg * dt₂
      = s + structuralRate p inputAvg * (dt₁ + dt₂) := by ring
  rw [hmul] at h
  simpa [maintainStructural] using h

/-! ## Das geglättete Gate -/

/-- Das Gate liegt in `[0,1]`. -/
theorem smoothGate_mem (width : ℝ) (hwidth : 0 < width) (error : ℝ) :
    0 ≤ smoothGate width error ∧ smoothGate width error ≤ 1 := by
  unfold smoothGate
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left 1 (error / width))

/-- Das Gate wächst monoton mit dem Fehler. -/
theorem smoothGate_mono {width : ℝ} (hwidth : 0 < width) {e₁ e₂ : ℝ} (he : e₁ ≤ e₂) :
    smoothGate width e₁ ≤ smoothGate width e₂ := by
  have hdiv : e₁ / width ≤ e₂ / width := (div_le_div_iff_of_pos_right hwidth).mpr he
  unfold smoothGate
  rw [max_le_iff]
  constructor
  · exact le_max_left _ _
  · exact le_trans (min_le_min (le_refl _) hdiv) (le_max_right _ _)

/-- Das Gate ist stetig. -/
theorem continuous_smoothGate (width : ℝ) (hwidth : 0 < width) :
    Continuous (fun error : ℝ => smoothGate width error) := by
  unfold smoothGate
  have h1 : Continuous (fun error : ℝ => error / width) := continuous_id.div_const width
  exact Continuous.max continuous_const (Continuous.min continuous_const h1)

/-- **Die geglättete Überschussstrafe.** Die Stärke der Abschwächung wächst stetig
mit dem Feuerüberschuss; bei einem Fehler von mindestens der Bandbreite erreicht sie
ihren vollen Wert. Damit springt die Wartungsrate am Feuerratenziel nicht mehr.
Rust: der zweite Zweig von `LocalHomeostasis::maintain`. -/
theorem penalty_grows_continuously (p : HomeostasisParams) {inputAvg : ℝ}
    (hinput : inputAvg < p.targetInput) {e : ℝ} (he : 0 < e)
    (hwidth : 0 < p.transitionWidth) (hebig : p.transitionWidth ≤ e) :
    intrinsicRateMissingInput p (p.targetRate + e) inputAvg
      = p.kIntrinsic * (-(e
          + (p.targetInput - inputAvg) * smoothGateRule p.transitionWidth e)) := by
  have hgate : smoothGate p.transitionWidth e = 1 := by
    unfold smoothGate
    have hq : 1 ≤ e / p.transitionWidth := by
      rw [le_div_iff₀ hwidth]
      linarith
    rw [min_eq_left hq, max_eq_right (by linarith)]
  have hrule : smoothGateRule p.transitionWidth e = smoothGate p.transitionWidth e := by
    unfold smoothGateRule
    rw [if_neg (by linarith : ¬ (p.transitionWidth ≤ 0))]
  have hcancel : p.targetRate + e - p.targetRate = e := by ring
  dsimp only [intrinsicRateMissingInput]
  rw [hcancel, hrule, hgate]
  rw [max_eq_right (le_of_lt he)]

end
end NERVA
