/-
# NERVA — Gewichtsgrenzen und Publikation der Lernbeiträge

Portiert `src/primitives/weight.rs`, `src/learning/bounds.rs` und
`src/learning/weight_update.rs`:

* `softUpdate` — die **weiche Landung** des Lernschritts (`room·(1 - e^{-|δ|/room})`),
  die seit dem 25.11.2026 die Regel bildet.
* `applyDeltaClamped` — die frühere harte Beschneidung als Vergleichsmaßstab.
* `publish` — Publikation im Modus `Accumulated` mit Rest (`residual`) und
  abgeschnittenem Anteil (`clipped_delta`).

Die zentralen Sätze sind:

* `softUpdate_mem` — die Gewichtsobergrenze bleibt erhalten.
* `softUpdate_nonneg` — **kein Vorzeichenwechsel**: ein Gewicht bleibt eine nichtnegative
  Magnitude (Grundregel 8).
* `softUpdate_zero` — ohne Lerndruck ändert sich das Gewicht nicht.
* `softUpdate_strict_up` — **keine Quantisierung**: verschiedene Lerndrücke ergeben
  verschiedene Gewichte.
* `applyDelta_quantizes` — zum Vergleich: die **harte** Beschneidung bildet alle
  Schritte jenseits der Grenze auf denselben Wert ab.
* `publish_conservation` — **Erhaltungssatz**: `neues Gewicht + Rest + abgeschnittener
  Anteil = altes Gewicht + alter Rest + δ`. Es entsteht und verschwindet keine Masse.
* `publish_clipped_not_carried` — der abgeschnittene Anteil wird **nicht** in den Rest
  übernommen; er wird verworfen und nicht zu späterer Schuld.
-/
import Mathlib
import NERVA.Core.Basic

namespace NERVA

noncomputable section

/-! ## Weiche Landung -/

/-- Die weiche Teilstufe in Richtung „nach oben": `room · (1 - e^{-δ/room})`.

Rust: `learning::bounds::soft_step`. -/
def softStepUp (room delta : ℝ) : ℝ := room * (1 - Real.exp (-(delta / room)))

/-- Die weiche Teilstufe ist nichtnegativ. -/
theorem softStepUp_nonneg {room delta : ℝ} (hr : 0 < room) (hd : 0 ≤ delta) :
    0 ≤ softStepUp room delta := by
  unfold softStepUp
  have hx : 0 ≤ delta / room := div_nonneg hd hr.le
  have hexp : Real.exp (-(delta / room)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by have := neg_nonpos.mpr hx; simpa using this)
  have : 0 ≤ 1 - Real.exp (-(delta / room)) := by linarith
  exact mul_nonneg hr.le this

/-- Die weiche Teilstufe bleibt strikt unter dem verfügbaren Raum. -/
theorem softStepUp_lt_room {room delta : ℝ} (hr : 0 < room) (hd : 0 ≤ delta) :
    softStepUp room delta < room := by
  unfold softStepUp
  have hexp : 0 < Real.exp (-(delta / room)) := Real.exp_pos _
  have : 1 - Real.exp (-(delta / room)) < 1 := by linarith
  simpa [mul_comm] using mul_lt_mul_of_pos_right this hr

/-- Die weiche Landung eines Lernschritts: `room · (1 - e^{-|δ|/room})`, wobei `room`
der verbleibende Abstand zur Grenze in der Richtung des Schritts ist.

Die Regel verwendet diese Landung: der Schritt ist stetig und streng monoton, die
Grenzen bleiben erhalten, und ein Grenzwert wird nur asymptotisch erreicht.

Rust: `WeightBounds::soft_update`. -/
def softUpdate (b : WeightBounds) (w delta : ℝ) : ℝ :=
  if 0 ≤ delta then
    let room := b.max - w
    if room ≤ 0 then b.max else w + softStepUp room delta
  else
    let room := w - b.min
    if room ≤ 0 then b.min else w - softStepUp room (-delta)

/-- Die weiche Landung erhält die Gewichtsgrenzen. -/
theorem softUpdate_mem (b : WeightBounds) (w delta : ℝ) (hw : b.min ≤ w ∧ w ≤ b.max) :
    b.min ≤ softUpdate b w delta ∧ softUpdate b w delta ≤ b.max := by
  by_cases hdelta : 0 ≤ delta
  · by_cases hroom : b.max - w ≤ 0
    · have hs : softUpdate b w delta = b.max := by
        simp only [softUpdate, if_pos hdelta, if_pos hroom]
      rw [hs]
      exact ⟨b.min_le_max, le_rfl⟩
    · have hstep : 0 ≤ softStepUp (b.max - w) delta :=
        softStepUp_nonneg (by linarith) hdelta
      have hlt : softStepUp (b.max - w) delta < b.max - w :=
        softStepUp_lt_room (by linarith) hdelta
      have hs : softUpdate b w delta = w + softStepUp (b.max - w) delta := by
        simp only [softUpdate, if_pos hdelta, if_neg (by linarith : ¬ (b.max - w ≤ 0))]
      rw [hs]
      constructor <;> linarith
  · by_cases hroom : w - b.min ≤ 0
    · have hs : softUpdate b w delta = b.min := by
        simp only [softUpdate, if_neg hdelta, if_pos hroom]
      rw [hs]
      exact ⟨le_rfl, b.min_le_max⟩
    · have hstep : 0 ≤ softStepUp (w - b.min) (-delta) :=
        softStepUp_nonneg (by linarith) (by linarith)
      have hlt : softStepUp (w - b.min) (-delta) < w - b.min :=
        softStepUp_lt_room (by linarith) (by linarith)
      have hs : softUpdate b w delta = w - softStepUp (w - b.min) (-delta) := by
        simp only [softUpdate, if_neg hdelta, if_neg (by linarith : ¬ (w - b.min ≤ 0))]
      rw [hs]
      constructor <;> linarith

/-- Ein Gewicht bleibt nach einem Lernschritt eine nichtnegative Magnitude. -/
theorem softUpdate_nonneg (b : WeightBounds) (w delta : ℝ) (hw : b.min ≤ w ∧ w ≤ b.max) :
    0 ≤ softUpdate b w delta :=
  le_trans b.min_nonneg (softUpdate_mem b w delta hw).1

/-- Ohne Lerndruck ändert sich das Gewicht nicht. -/
theorem softUpdate_zero (b : WeightBounds) (w : ℝ) (hw : b.min ≤ w ∧ w ≤ b.max) :
    softUpdate b w 0 = w := by
  by_cases hroom : b.max - w ≤ 0
  · have hs : softUpdate b w 0 = b.max := by
      simp only [softUpdate, if_pos le_rfl, if_pos hroom]
    rw [hs]
    exact le_antisymm (by linarith) hw.2
  · have hs : softUpdate b w 0 = w + softStepUp (b.max - w) 0 := by
      simp only [softUpdate, if_pos le_rfl, if_neg (by linarith : ¬ (b.max - w ≤ 0))]
    rw [hs]
    have hz : softStepUp (b.max - w) 0 = 0 := by
      unfold softStepUp
      rw [zero_div, neg_zero, Real.exp_zero]
      ring
    rw [hz]
    ring

/-- **Keine Quantisierung.** Zwei verschiedene Lerndrücke ergeben zwei verschiedene
Gewichte, solange die Schranke nicht bereits erreicht ist. -/
theorem softUpdate_strict_up (b : WeightBounds) {w delta₁ delta₂ : ℝ} (hw : w < b.max)
    (hd₁ : 0 ≤ delta₁) (hd₂ : delta₁ < delta₂) :
    softUpdate b w delta₁ < softUpdate b w delta₂ := by
  have hroom : 0 < b.max - w := by linarith
  have hd₂' : 0 ≤ delta₂ := le_trans hd₁ (le_of_lt hd₂)
  have hstep : softStepUp (b.max - w) delta₁ < softStepUp (b.max - w) delta₂ := by
    unfold softStepUp
    have hq'' : delta₁ / (b.max - w) < delta₂ / (b.max - w) :=
      (div_lt_div_iff_of_pos_right hroom).mpr (by linarith)
    have hq' : -(delta₁ / (b.max - w)) > -(delta₂ / (b.max - w)) := neg_lt_neg hq''
    have hexp : Real.exp (-(delta₁ / (b.max - w))) > Real.exp (-(delta₂ / (b.max - w))) :=
      Real.exp_lt_exp.mpr hq'
    have : 1 - Real.exp (-(delta₁ / (b.max - w))) < 1 - Real.exp (-(delta₂ / (b.max - w))) := by
      linarith
    exact mul_lt_mul_of_pos_left this hroom
  simp only [softUpdate, if_pos hd₁, if_neg (by linarith : ¬ (b.max - w ≤ 0)),
    if_pos hd₂', if_neg (by linarith : ¬ (b.max - w ≤ 0))]
  linarith

/-! ## Harte Beschneidung als Vergleichsmaßstab -/

/-- Gewicht plus signierter Schritt, anschließend **hart** beschnitten.

Dies ist die frühere Regel. Sie quantisiert den Lerndruck: alle Schritte jenseits der
Grenze ergeben denselben Wert (`applyDelta_quantizes`). Die Regel verwendet heute
`softUpdate`; diese Funktion bleibt als Vergleichsmaßstab erhalten.

Rust: `Weight::clamp_to`. -/
def applyDeltaClamped (b : WeightBounds) (w delta : ℝ) : ℝ := b.clamp (w + delta)

/-- Die harte Beschneidung landet stets im erlaubten Intervall. -/
theorem applyDeltaClamped_mem (b : WeightBounds) (w delta : ℝ) :
    b.min ≤ applyDeltaClamped b w delta ∧ applyDeltaClamped b w delta ≤ b.max :=
  WeightBounds.clamp_mem b (w + delta)

/-- **Die harte Beschneidung quantisiert den Lerndruck.** Alle Schritte, die über die
Obergrenze hinausgehen, werden auf denselben Wert abgebildet. Der Lerndruck geht
dabei als Information verloren; die weiche Landung vermeidet das. -/
theorem applyDelta_quantizes (b : WeightBounds) (w delta₁ delta₂ : ℝ)
    (h₁ : w + delta₁ ≥ b.max) (h₂ : w + delta₂ ≥ b.max) :
    applyDeltaClamped b w delta₁ = applyDeltaClamped b w delta₂ := by
  have : b.max ≤ w + delta₁ := h₁
  have : b.max ≤ w + delta₂ := h₂
  have e₁ : Min.min b.max (w + delta₁) = b.max := min_eq_left (by linarith)
  have e₂ : Min.min b.max (w + delta₂) = b.max := min_eq_left (by linarith)
  unfold applyDeltaClamped WeightBounds.clamp
  rw [e₁, e₂, max_eq_right (b.min_le_max)]

/-! ## Publikation mit Rest -/

/-- Das Ergebnis einer Publikation. Rust: `weight_update::Publication`. -/
structure Publication where
  /-- Das veröffentlichte Gewicht. -/
  weight : ℝ
  /-- Der nicht veröffentlichte Rest (wird beim nächsten Schritt mit verrechnet). -/
  residual : ℝ
  /-- Der abgeschnittene Anteil des Schritts (wird verworfen). -/
  clippedDelta : ℝ
  /-- Der Anteil, der das Gewicht nicht erreicht hat. Im Modus `Accumulated` ist er
  null, weil die weiche Landung im Rest verbleibt und erneut angeboten wird.
  Rust: `weight_update::Publication::rounding_error`. -/
  roundingError : ℝ

/-- Publikation im Modus `Accumulated`: der Rest wird einbehalten, der abgeschnittene
Anteil wird verworfen. Die Gewichtsänderung landet weich an der Grenze.
Rust: `weight_update::publish` mit `WeightUpdateMode::Accumulated`. -/
def publish (b : WeightBounds) (w residual delta : ℝ) : Publication :=
  let old := w
  let low := b.min - old
  let high := b.max - old
  let pending := residual + delta
  let allowed := Max.max low (Min.min high pending)
  let next := softUpdate b old allowed
  let actual := next - old
  let carry := allowed - actual
  ⟨next, carry, pending - allowed, 0⟩

/-- Das veröffentlichte Gewicht liegt im erlaubten Intervall. -/
theorem publish_mem (b : WeightBounds) (w residual delta : ℝ) (hw : b.min ≤ w ∧ w ≤ b.max) :
    b.min ≤ (publish b w residual delta).weight
      ∧ (publish b w residual delta).weight ≤ b.max := by
  unfold publish
  exact softUpdate_mem b w (Max.max (b.min - w) (Min.min (b.max - w) (residual + delta))) hw

/-- **Erhaltungssatz.** Gewicht plus Rest plus abgeschnittener Anteil bleiben
konstant: es entsteht und verschwindet keine Masse. -/
theorem publish_conservation (b : WeightBounds) (w residual delta : ℝ) :
    (publish b w residual delta).weight + (publish b w residual delta).residual
        + (publish b w residual delta).clippedDelta
      = w + residual + delta := by
  unfold publish
  ring

/-- Der abgeschnittene Anteil ist genau der Anteil, der das Intervall verlassen hat. -/
theorem publish_clipped_eq (b : WeightBounds) (w residual delta : ℝ) :
    (publish b w residual delta).clippedDelta
      = (residual + delta)
        - Max.max (b.min - w) (Min.min (b.max - w) (residual + delta)) := rfl

/-- **Der abgeschnittene Anteil wird nicht in den Rest übernommen.** Der neue Rest
enthält nur den *innerhalb* des Intervisters liegenden Anteil; die abgeschnittene Masse
wird verworfen und nicht zu späterer Schuld (Rust-Invariant: „clipped mass never
becomes future debt"). -/
theorem publish_clipped_not_carried (b : WeightBounds) (w residual delta : ℝ) :
    (publish b w residual delta).residual
      = Max.max (b.min - w) (Min.min (b.max - w) (residual + delta))
        - ((publish b w residual delta).weight - w) := by
  unfold publish
  rfl

/-- Der realisierte Schritt bleibt zwischen der unteren und der oberen
Schranke des erlaubten Schrittbereichs. -/
theorem publish_change_in_bounds (b : WeightBounds) (w residual delta : ℝ)
    (hw : b.min ≤ w ∧ w ≤ b.max) :
    b.min - w ≤ (publish b w residual delta).weight - w
      ∧ (publish b w residual delta).weight - w ≤ b.max - w := by
  have hmem := publish_mem b w residual delta hw
  constructor <;> linarith

/-- Der Rest ist genau die Differenz zwischen dem erlaubten und dem realisierten
Schritt: die Restmasse korrigiert, sie erzeugt keine neue Masse. -/
theorem publish_residual_eq (b : WeightBounds) (w residual delta : ℝ) :
    (publish b w residual delta).residual
      = Max.max (b.min - w) (Min.min (b.max - w) (residual + delta))
        - ((publish b w residual delta).weight - w) := by
  unfold publish
  rfl

end
end NERVA
