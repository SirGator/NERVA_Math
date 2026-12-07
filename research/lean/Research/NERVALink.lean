/-
# Brücke zur NERVA-Bibliothek

Dieses Modul ist die formale Anknüpfung zwischen dem Forschungsbereich und der
produktiven Bibliothek `NERVA`. Es beantwortet drei Fragen.

## 1. Ist der Spurabfall des Modells durch den NERVA-Abklingfaktor realisierbar?

Der Meilenstein (`Research.Model.TwoAssociation`) verlangt `0 < rho < 1` für
den Spurabfall. Der NERVA-Abklingfaktor `decayFactor` liefert genau Werte in
`(0, 1]`. Die konkrete Meilenstein-Konstante `rho = 1/2` ist sogar *exakt*
durch den echten Abklingfaktor darstellbar (`decayFactor_half`) — der
Meilenstein ist also nicht an einem idealisierten Abfall gescheitert.

## 2. Unterscheidet die NERVA-Regel verschiedene Lerndrücke?

Die Regel der Bibliothek ist die **weiche Landung** `softUpdate`
(`src/learning/bounds.rs`). Sie unterscheidet zwei verschiedene Lerndrücke —
im Gegensatz zur historischen harten Klemmung, die den Lerndruck *quantisiert*.
Beides ist hier formal gegenübergestellt (`soft_landing_distinguishes` /
`hard_clamp_quantizes`).

Der Forschungsbereich rechnet in `Research.Model.TwoAssociation` bewusst mit
der harten Klemmung, weil sie geschlossene Ausdrücke erlaubt. Die Übertragung
auf die weiche Landung leistet `Research.Model.SoftLanding`.

## 3. Was gilt *nicht*?

Eine Lean-Aussage gilt für das formalisierte Modell. Offen bleiben

* die numerische Übertragbarkeit auf `f32`,
* die Wechselwirkung mit den übrigen NERVA-Mechanismen (Homöostase,
  Wettbewerb, STDP-Kernel),
* die experimentelle Wirksamkeit.

Diese Einschränkung ist Teil der Spezifikation (`SPEC.md` §12) und wird hier
nicht verschwiegen.
-/
import Mathlib
import NERVA.Core.Basic
import NERVA.Dynamics.Decay
import NERVA.Learning.WeightUpdate
import Research.Goals
import Research.Model.TwoAssociation
import Research.Model.SoftLanding

namespace Research
namespace NERVALink

/-! ## Der Spurabfall -/

/-- **Der Abklingfaktor liegt im Bereich `(0, 1]`.**

Das ist genau der Bereich, den das Meilensteinmodell für den Spurabfall
verlangt (`0 < rho < 1`; der Wert `1` entspricht der Zeit `0`). -/
theorem decayFactor_range (elapsedUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    0 < NERVA.decayFactor elapsedUs tauUs ∧ NERVA.decayFactor elapsedUs tauUs ≤ 1 :=
  ⟨NERVA.decayFactor_pos elapsedUs h, NERVA.decayFactor_le_one elapsedUs h⟩

/-- **Der Abklingfaktor ist monoton fallend in der Zeit.**

Ein späterer Abtastpunkt kann nie einen *größeren* Spurwert liefern. Das ist
die formale Grundlage dafür, dass die Spur „verklungen“ ist, wenn genügend
Zeit vergangen ist. -/
theorem decayFactor_mono {elapsed₁ elapsed₂ : ℕ} {tauUs : ℝ} (h : 0 < tauUs)
    (hn : elapsed₁ ≤ elapsed₂) :
    NERVA.decayFactor elapsed₂ tauUs ≤ NERVA.decayFactor elapsed₁ tauUs := by
  have h1 : ((elapsed₁ : ℝ)) / tauUs ≤ ((elapsed₂ : ℝ)) / tauUs :=
    div_le_div_of_nonneg_right (by exact_mod_cast hn) (le_of_lt h)
  have h2 : -((elapsed₂ : ℝ)) / tauUs ≤ -((elapsed₁ : ℝ)) / tauUs := by
    rw [neg_div, neg_div]
    exact neg_le_neg h1
  unfold NERVA.decayFactor
  exact Real.exp_le_exp.mpr h2

/-- **Die Meilenstein-Konstante `rho = 1/2` ist durch den echten Abklingfaktor
darstellbar.**

Mit der Zeitkonstante `tau = 1 / log 2` (in Mikrosekunden) liefert der
NERVA-Abklingfaktor nach einer Mikrosekunde genau `1/2`. Der Meilenstein ist
damit nicht von einem idealisierten Abfall abhängig, sondern von der in der
Bibliothek tatsächlich implementierten Kurve. -/
theorem decayFactor_half : NERVA.decayFactor 1 (1 / Real.log 2) = 1 / 2 := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hdiv : (1 : ℝ) / (1 / Real.log 2) = Real.log 2 := by field_simp
  unfold NERVA.decayFactor
  simp only [Nat.cast_one]
  rw [neg_div, hdiv, Real.exp_neg]
  rw [Real.exp_log (by norm_num)]
  norm_num

/-! ## Harte Klemmung gegen weiche Landung -/

/-- **Die harte Klemmung quantisiert den Lerndruck.**

Zwei verschiedene Lerndrücke, die beide über die Schranke hinausführen,
ergeben denselben Zustand. Das ist der in `docs/LEAN.md` dokumentierte Befund
der historischen NERVA-Regel. -/
theorem hard_clamp_quantizes {lo hi x δ₁ δ₂ : ℝ} (hlo : lo ≤ hi) (_hx : lo ≤ x)
    (hδ₁ : hi - x ≤ δ₁) (hδ₂ : hi - x ≤ δ₂) :
    max lo (min hi (x + δ₁)) = max lo (min hi (x + δ₂)) := by
  have hmin₁ : min hi (x + δ₁) = hi := min_eq_left (by linarith)
  have hmin₂ : min hi (x + δ₂) = hi := min_eq_left (by linarith)
  rw [hmin₁, hmin₂, max_eq_right hlo]

/-- **Die weiche Landung unterscheidet verschiedene Lerndrücke.**

Zwei verschiedene Lerndrücke ergeben zwei verschiedene Gewichte, solange die
obere Schranke nicht erreicht ist. Damit bleibt der Lerndruck *informativ* —
die Voraussetzung dafür, dass eine Lernregel Information tragen kann. -/
theorem soft_landing_distinguishes (b : NERVA.WeightBounds) {w δ₁ δ₂ : ℝ}
    (_hw : b.min ≤ w ∧ w ≤ b.max) (hmax : w < b.max) (hd₁ : 0 ≤ δ₁)
    (hd₂ : δ₁ < δ₂) :
    NERVA.softUpdate b w δ₁ < NERVA.softUpdate b w δ₂ :=
  NERVA.softUpdate_strict_up b hmax hd₁ hd₂

/-- **Die weiche Landung erreicht die obere Schranke nicht.**

Der Grenzwert wird nur asymptotisch angenähert. -/
theorem soft_landing_never_reaches_bound (b : NERVA.WeightBounds) {w δ : ℝ}
    (hw : b.min ≤ w ∧ w ≤ b.max) (hmax : w < b.max) (hd : 0 ≤ δ) :
    NERVA.softUpdate b w δ < b.max := by
  by_cases hdelta : 0 ≤ δ
  · rw [Tam.softUpdate_up b w δ hd hmax]
    have hstep := NERVA.softStepUp_lt_room (show (0 : ℝ) < b.max - w by linarith) hd
    linarith
  · have hlt : δ < 0 := lt_of_not_ge hdelta
    have hd' : 0 ≤ -δ := le_of_lt (neg_pos.mpr hlt)
    by_cases hmin : b.min < w
    · rw [Tam.softUpdate_down b w δ hlt hmin]
      have hstep := NERVA.softStepUp_lt_room (show (0 : ℝ) < w - b.min by linarith) hd'
      linarith
    · have heq : b.min = w := le_antisymm hw.1 (le_of_not_gt hmin)
      have hres : NERVA.softUpdate b b.min δ = b.min := by
        simp [NERVA.softUpdate, not_le_of_gt hlt]
      rw [← heq, hres]
      linarith

/-! ## Die Grenzen der Übertragung -/

/-- **Die weiche Landung erhält die Schranken.**

Dies ist die formale Grundlage von G0 (Stabilität) in der Bibliothek: das
Gewicht kann die Schranke nicht verlassen. -/
theorem soft_landing_preserves_bounds (b : NERVA.WeightBounds) (w δ : ℝ)
    (hw : b.min ≤ w ∧ w ≤ b.max) :
    b.min ≤ NERVA.softUpdate b w δ ∧ NERVA.softUpdate b w δ ≤ b.max :=
  NERVA.softUpdate_mem b w δ hw

/-- **Ohne Lerndruck ändert sich nichts.**

Diese Aussage trägt die *Nicht-Beeinträchtigung*: ein Kanal, der keinen
Lerndruck bekommt, wird von der Erfahrung eines anderen Kanals nicht
verändert. -/
theorem soft_landing_no_drive (b : NERVA.WeightBounds) (w : ℝ)
    (hw : b.min ≤ w ∧ w ≤ b.max) : NERVA.softUpdate b w 0 = w :=
  NERVA.softUpdate_zero b w hw

end NERVALink
end Research
