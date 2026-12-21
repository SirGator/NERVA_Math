/-
# NERVA Token — Kontraktion der ganzen Schleife

Der Forschungsplan (§4) verlangt eine Aussage über **Konvergenz und Stabilität**
zyklischer Netze. Für den vereinfachten Übergang

  `h_{k+1} = φ(W h_k + U x)`

ist `L_φ · ‖W‖ < 1` eine hinreichende Bedingung für Kontraktion (`L_φ` ist die
Lipschitz-Konstante von `φ`).

Diese Datei formalisiert diese Bedingung in der skalaren Fassung und überträgt
sie auf die bestehende NERVA-Zellendynamik, ohne eine zweite Physik einzuführen:
`Token.Neurons.StateTransitions` zeigt die Kontraktion **gegen das Ziel**, hier
kommt die allgemeine Aussage über beliebige Zustandspaare und die Eindeutigkeit
des Fixpunkts dazu.

Zentrale Sätze:

* `dist_iterate_le` — zwei Läufe bleiben nach `k` Schritten höchstens
  `q^k · d(s₀, s₀')` auseinander.
* `dist_iterate_tendsto` — für `q < 1` konvergieren die beiden Läufe
  gegeneinander.
* `dist_foldl_shared_inputs_le` / `dist_read_foldl_shared_inputs_le` — gleiche,
  wechselnde Eingaben schwächen unter gleichmäßiger Zustandskontraktion die
  Differenz zwischen früheren Zuständen geometrisch ab. Für einen Lipschitz-
  Readout kommt dessen Verstärkungsfaktor hinzu.
* `fixedPoint_unique` — eine Kontraktion mit `q < 1` hat höchstens einen Fixpunkt.
* `isContraction_linearStep` — die skalare Fassung von `L_φ · ‖W‖ < 1`.
* `abs_linearStep_iterate_le` — dieselbe Bedingung als Schranke über `k` Schritte.
* `isContraction_transition` / `transition_eq_target_of_fixed` — die bestehende
  NERVA-Zelle erfüllt die Bedingung mit `q = exp(-Δt/τ)`; ihr einziger Fixpunkt
  ist das Ziel.

**Grenze dieser Datei.** Der Plan hält ausdrücklich fest, dass eine starke
Kontraktion nicht automatisch optimal ist: sie schwächt auch relevante
Informationen und Gradienten schnell ab. `abs_linearStep_iterate_le` ist genau
diese Abschwächung — ob sie zu schnell ist, ist eine experimentelle Frage
(Reihe R11), keine mathematische.
-/
import Mathlib
import NERVA.Dynamics.Decay
import Token.Neurons.StateTransitions

namespace NERVA.Token

noncomputable section

/-- Ein Schritt kontrahiert mit Faktor `q`, wenn er Abstände höchstens um `q`
verkleinert. -/
def IsContraction {S : Type} [MetricSpace S] (q : ℝ) (step : S → S) : Prop :=
  ∀ s s' : S, dist (step s) (step s') ≤ q * dist s s'

/-- **Geometrische Schranke.** Zwei Läufe bleiben nach `k` Schritten höchstens
`q^k · d(s₀, s₀')` auseinander. -/
theorem dist_iterate_le {S : Type} [MetricSpace S] {q : ℝ} {step : S → S}
    (h : IsContraction q step) (hq : 0 ≤ q) (k : ℕ) (s s' : S) :
    dist (step^[k] s) (step^[k] s') ≤ q ^ k * dist s s' := by
  induction k generalizing s s' with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc dist (step (step^[k] s)) (step (step^[k] s'))
        ≤ q * dist (step^[k] s) (step^[k] s') := h _ _
      _ ≤ q * (q ^ k * dist s s') := mul_le_mul_of_nonneg_left (ih s s') hq
      _ = q ^ (k + 1) * dist s s' := by rw [pow_succ]; ring

/-- A common input suffix attenuates the difference caused by two
different prefixes if each input-conditioned transition contracts
in the state with a uniform factor. The inputs may vary over time. -/
theorem dist_foldl_shared_inputs_le {S I : Type} [MetricSpace S]
    {q : ℝ} {step : S → I → S}
    (h : ∀ input, IsContraction q (fun state => step state input))
    (hq : 0 ≤ q) (suffix : List I) (left right : S) :
    dist (suffix.foldl step left) (suffix.foldl step right) ≤
      q ^ suffix.length * dist left right := by
  induction suffix generalizing left right with
  | nil => simp
  | cons input rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    calc
      dist (rest.foldl step (step left input)) (rest.foldl step (step right input))
          ≤ q ^ rest.length * dist (step left input) (step right input) := ih _ _
      _ ≤ q ^ rest.length * (q * dist left right) :=
        mul_le_mul_of_nonneg_left (h input left right) (pow_nonneg hq _)
      _ = q ^ (rest.length + 1) * dist left right := by rw [pow_succ, mul_assoc]

/-- A readout with state Lipschitz constant `gain` preserves the
geometric upper bound up to that constant. -/
theorem dist_read_foldl_shared_inputs_le {S I O : Type} [MetricSpace S] [MetricSpace O]
    {q gain : ℝ} {step : S → I → S} {read : S → O}
    (h : ∀ input, IsContraction q (fun state => step state input))
    (hq : 0 ≤ q) (hGain : 0 ≤ gain)
    (hRead : ∀ left right, dist (read left) (read right) ≤ gain * dist left right)
    (suffix : List I) (left right : S) :
    dist (read (suffix.foldl step left)) (read (suffix.foldl step right)) ≤
      gain * (q ^ suffix.length * dist left right) := by
  exact (hRead _ _).trans
    (mul_le_mul_of_nonneg_left (dist_foldl_shared_inputs_le h hq suffix left right) hGain)

/-- **Konvergenz.** Für `q < 1` konvergieren zwei Läufe gegeneinander. -/
theorem dist_iterate_tendsto {S : Type} [MetricSpace S] {q : ℝ} {step : S → S}
    (h : IsContraction q step) (hq0 : 0 ≤ q) (hq1 : q < 1) (s s' : S) :
    Filter.Tendsto (fun k : ℕ => dist (step^[k] s) (step^[k] s')) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun k : ℕ => q ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hmul : Filter.Tendsto (fun k : ℕ => q ^ k * dist s s') Filter.atTop
      (nhds (0 * dist s s')) := hpow.mul tendsto_const_nhds
  rw [zero_mul] at hmul
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => dist_iterate_le h hq0 k s s') hmul

/-- A posteriori error after the last transition of a contraction. -/
theorem fixedPoint_error_after_step {S : Type} [MetricSpace S]
    {q : ℝ} {step : S → S} (h : IsContraction q step)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (s fixed : S) (hf : step fixed = fixed) :
    dist (step s) fixed ≤ q / (1 - q) * dist s (step s) := by
  have hc := h s fixed
  rw [hf] at hc
  have ht := mul_le_mul_of_nonneg_left (dist_triangle s (step s) fixed) hq0
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hq1)]
  linarith

/-- **Eindeutigkeit des Fixpunkts.** Eine Kontraktion mit `q < 1` hat höchstens
einen Fixpunkt. -/
theorem fixedPoint_unique {S : Type} [MetricSpace S] {q : ℝ} {step : S → S}
    (h : IsContraction q step) (hq : q < 1) {s s' : S}
    (hs : step s = s) (hs' : step s' = s') : s = s' := by
  by_contra hne
  have hpos : 0 < dist s s' := dist_pos.mpr hne
  have hle : dist s s' ≤ q * dist s s' := by
    calc dist s s' = dist (step s) (step s') := by rw [hs, hs']
      _ ≤ q * dist s s' := h s s'
  have hlt : q * dist s s' < 1 * dist s s' := mul_lt_mul_of_pos_right hq hpos
  linarith

/-- Der vereinfachte Übergang `h ↦ φ(W h + U x)` des Plans (§4). -/
def linearStep (φ : ℝ → ℝ) (W U x : ℝ) (h : ℝ) : ℝ :=
  φ (W * h + U * x)

/-- **Kontraktionsbedingung.** Ist `φ` Lipschitz mit Konstante `L`, kontrahiert der
Übergang mit `L · |W|` — die skalare Fassung von `L_φ · ‖W‖ < 1`. -/
theorem isContraction_linearStep {φ : ℝ → ℝ} {L : ℝ}
    (hφ : ∀ a b : ℝ, |φ a - φ b| ≤ L * |a - b|) (W U x : ℝ) :
    IsContraction (L * |W|) (linearStep φ W U x) := by
  intro s s'
  rw [Real.dist_eq, Real.dist_eq]
  dsimp [linearStep]
  calc |φ (W * s + U * x) - φ (W * s' + U * x)|
      ≤ L * |W * s + U * x - (W * s' + U * x)| := hφ _ _
    _ = L * |W * (s - s')| := by
        have hsub : W * s + U * x - (W * s' + U * x) = W * (s - s') := by ring
        rw [hsub]
    _ = L * (|W| * |s - s'|) := by rw [abs_mul]
    _ = L * |W| * |s - s'| := by ring

/-- **Hinreichende Bedingung des Plans.** Gilt `L · |W| < 1`, hat der Übergang
höchstens einen Fixpunkt. -/
theorem linearStep_fixedPoint_unique {φ : ℝ → ℝ} {L : ℝ}
    (hφ : ∀ a b : ℝ, |φ a - φ b| ≤ L * |a - b|) {W U x : ℝ} (hW : L * |W| < 1)
    {h₁ h₂ : ℝ} (h₁' : linearStep φ W U x h₁ = h₁) (h₂' : linearStep φ W U x h₂ = h₂) :
    h₁ = h₂ :=
  fixedPoint_unique (isContraction_linearStep hφ W U x) hW h₁' h₂'

/-- **Abschwächung über `k` Schritte.** Dieselbe Bedingung als Schranke: der
Abstand zweier Läufe schrumpft geometrisch mit `L · |W|`. -/
theorem abs_linearStep_iterate_le {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ a b : ℝ, |φ a - φ b| ≤ L * |a - b|) (W U x : ℝ) (k : ℕ) (h₁ h₂ : ℝ) :
    |(linearStep φ W U x)^[k] h₁ - (linearStep φ W U x)^[k] h₂|
      ≤ (L * |W|) ^ k * |h₁ - h₂| := by
  have h := dist_iterate_le (isContraction_linearStep hφ W U x)
    (mul_nonneg hL (abs_nonneg W)) k h₁ h₂
  simpa [Real.dist_eq] using h

/-- **Die bestehende NERVA-Zelle erfüllt die Bedingung.** Der Token-Schritt
kontrahiert mit `q = exp(-Δt/τ)` — ohne zweite Neuronenphysik. -/
theorem isContraction_transition (target : ℝ) (dtUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    IsContraction (decayFactor dtUs tauUs) (fun s => transition s target dtUs tauUs) := by
  intro s s'
  simp only [Real.dist_eq, transition_eq, decayTowards]
  have hsub : target + (s - target) * decayFactor dtUs tauUs
      - (target + (s' - target) * decayFactor dtUs tauUs)
      = (s - s') * decayFactor dtUs tauUs := by ring
  have hk : 0 ≤ decayFactor dtUs tauUs := (decayFactor_pos dtUs h).le
  rw [hsub, abs_mul, abs_of_nonneg hk, mul_comm]

/-- Der Token-Schritt hat bei echtem Zeitverlauf höchstens einen Fixpunkt. -/
theorem transition_fixedPoint_unique (target : ℝ) {dtUs : ℕ} {tauUs : ℝ} (h : 0 < tauUs)
    (hdt : 0 < dtUs) {s s' : ℝ}
    (hs : transition s target dtUs tauUs = s) (hs' : transition s' target dtUs tauUs = s') :
    s = s' :=
  fixedPoint_unique (isContraction_transition target dtUs h) (decayFactor_lt_one h hdt) hs hs'

/-- **Der einzige Fixpunkt ist das Ziel.** Zusammen mit `transition_fixed` folgt:
ein Zustand, der den Schritt übersteht, ist das Gleichgewicht. -/
theorem transition_eq_target_of_fixed {target s : ℝ} {dtUs : ℕ} {tauUs : ℝ} (h : 0 < tauUs)
    (hdt : 0 < dtUs) (hs : transition s target dtUs tauUs = s) : s = target :=
  transition_fixedPoint_unique target h hdt hs (transition_fixed target dtUs tauUs)

end
end NERVA.Token
