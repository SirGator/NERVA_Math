/-
# NERVA Token — Diskrete Zustandsübergänge

Der Architekturplan (§5, §7) beschreibt die Token-Verarbeitung als interne
Berechnungsschleife mit diskreten Schritten `s⁽ᵏ⁺¹⁾ = Φ(s⁽ᵏ⁾, x⁽ᵏ⁾)`.

Diese Datei zeigt, dass dafür **keine zweite Neuronenphysik** gebraucht wird: der
bestehende zeitabhängige LIF-Schritt `NERVA.decayTowards` ist bereits der gesuchte
diskrete Übergang. `transition` ist deshalb nur das Token-Vokabular für diese
Funktion, und alle Sätze werden aus `NERVA.Dynamics.Decay` wiederverwendet statt
neu bewiesen.

Zentrale Sätze:

* `transition_fixed` — das Ziel ist Fixpunkt (Gleichgewicht ohne Eingang).
* `transition_contract` — der Abstand zum Ziel schrumpft um `exp(-Δt/τ)`.
* `transition_split` — Zeit-Splitting: zwei Teilschritte sind identisch zu einem
  Schritt über die Gesamtdauer.
* `unroll_contract` — nach `k` Schritten gilt exakt
  `|Φᵏ(s) - ziel| = exp(-Δt/τ)^k · |s - ziel|`.
* `unroll_le` — der Abstand zum Ziel wächst nie (Stabilität der Schleife).

Die Iteration selbst kommt aus Mathlib (`Function.iterate`); es gibt bewusst keine
eigene Iterationsdefinition.
-/
import Mathlib
import NERVA.Dynamics.Decay

namespace NERVA.Token

noncomputable section

/-- Diskreter Zustandsübergang eines Token-Schritts: der Zustand `s` relaxiert über
`dtUs` gegen das aus dem aggregierten Eingang abgeleitete Ziel `target`.
Identisch zu `NERVA.decayTowards`. -/
def transition (s target : ℝ) (dtUs : ℕ) (tauUs : ℝ) : ℝ :=
  decayTowards s target dtUs tauUs

@[simp] theorem transition_eq (s target : ℝ) (dtUs : ℕ) (tauUs : ℝ) :
    transition s target dtUs tauUs = decayTowards s target dtUs tauUs := rfl

/-- Das Ziel ist ein Fixpunkt des Schritts. -/
theorem transition_fixed (target : ℝ) (dtUs : ℕ) (tauUs : ℝ) :
    transition target target dtUs tauUs = target :=
  decayTowards_fixed target dtUs tauUs

/-- Der Abstand zum Ziel schrumpft um den Abklingfaktor. -/
theorem transition_contract (s target : ℝ) (dtUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    |transition s target dtUs tauUs - target| = decayFactor dtUs tauUs * |s - target| :=
  decayTowards_contract s target dtUs h

/-- Ein Schritt vergrößert den Abstand zum Ziel nie. -/
theorem transition_le (s target : ℝ) (dtUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    |transition s target dtUs tauUs - target| ≤ |s - target| :=
  decayTowards_le s target dtUs h

/-- **Zeit-Splitting.** Zwei Schritte über `e₁` und `e₂` sind identisch zu einem
Schritt über `e₁ + e₂`. Die Zahl der internen Schritte ist damit eine reine
Rechenzeit-Frage, keine Semantik-Frage. -/
theorem transition_split (s target : ℝ) (e₁ e₂ : ℕ) {tauUs : ℝ} (h : 0 < tauUs) :
    transition (transition s target e₁ tauUs) target e₂ tauUs
      = transition s target (e₁ + e₂) tauUs :=
  decayTowards_split s target e₁ e₂ h

/-! ## Mehrfache Verwendung desselben Neurons -/

/-- Die interne Schleife: `k` Schritte mit **derselben** Übergangsfunktion, ausgeführt
über `Function.iterate` aus Mathlib. -/
def unroll (s target : ℝ) (dtUs : ℕ) (tauUs : ℝ) (k : ℕ) : ℝ :=
  (fun x => transition x target dtUs tauUs)^[k] s

@[simp] theorem unroll_zero (s target : ℝ) (dtUs : ℕ) (tauUs : ℝ) :
    unroll s target dtUs tauUs 0 = s := by
  simp [unroll]

/-- Ein weiterer Schritt ist ein Schritt vor der restlichen Schleife. -/
theorem unroll_succ (s target : ℝ) (dtUs : ℕ) (tauUs : ℝ) (k : ℕ) :
    unroll s target dtUs tauUs (k + 1)
      = unroll (transition s target dtUs tauUs) target dtUs tauUs k := by
  unfold unroll
  rw [Function.iterate_succ_apply]

/-- **Kontraktion der Schleife.** Nach `k` Schritten ist der Abstand zum Ziel exakt
um `exp(-Δt/τ)^k` geschrumpft — unabhängig davon, wie oft dasselbe Neuron
wiederverwendet wird. -/
theorem unroll_contract (s target : ℝ) (dtUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) (k : ℕ) :
    |unroll s target dtUs tauUs k - target| = decayFactor dtUs tauUs ^ k * |s - target| := by
  induction k generalizing s with
  | zero => simp [unroll]
  | succ k ih =>
    rw [unroll_succ, ih (transition s target dtUs tauUs), transition_contract s target dtUs h,
      pow_succ]
    ring

/-- **Stabilität.** Der Abstand zum Ziel wächst über beliebig viele Schritte nicht. -/
theorem unroll_le (s target : ℝ) (dtUs : ℕ) {tauUs : ℝ} (h : 0 < tauUs) (k : ℕ) :
    |unroll s target dtUs tauUs k - target| ≤ |s - target| := by
  rw [unroll_contract s target dtUs h k]
  have hpos : 0 ≤ decayFactor dtUs tauUs := (decayFactor_pos _ h).le
  have hpow : decayFactor dtUs tauUs ^ k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc decayFactor dtUs tauUs ^ k * decayFactor dtUs tauUs
          ≤ 1 * decayFactor dtUs tauUs := mul_le_mul_of_nonneg_right ih hpos
        _ = decayFactor dtUs tauUs := one_mul _
        _ ≤ 1 := decayFactor_le_one _ h
  exact mul_le_of_le_one_left (abs_nonneg _) hpow

end
end NERVA.Token
