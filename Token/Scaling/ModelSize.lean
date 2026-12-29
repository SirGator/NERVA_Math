/-
# NERVA Token — Die Grundvariablen eines skalierbaren Modells

Die Zieldefinition verlangt, dass sich ein Modell über wenige Grundvariablen
beschreiben lässt,

  `M(N, L, d, K, C, V)`

und dass sich die übrigen Einstellungen daraus ableiten (`Θ = f(N, L, d, K, C, V)`).
Diese Datei formalisiert die Grundvariablen und das, was sich heute
**mathematisch** aus ihnen ableiten lässt: die Kosten des neuronalen Backbones.
Schwellen, Lernraten, Routingfaktoren und die Kosten der Kontextverarbeitung
sind weiterhin offen — sie sind Forschungsgegenstand, keine Ableitung.

Zentrale Sätze:

* `synapses_withNeurons`, `backboneOps_withNeurons`, `neuronUpdates_withNeurons` —
  bei festem `d` und `K` wachsen Parameter und Rechenaufwand **linear** mit `N`.
* `backboneOps_eq` — `C_backbone = N · (d · K)`, also `O(N·d·K)`.
* `synapses_eq_connectionCount`, `backboneOps_eq_signalOperations` — die Zählung
  stimmt mit `Complexity/Parameters` und `Complexity/Operations` überein; es gibt
  keine zweite Zählung.
* `backboneOps_withContext`, `backboneOps_withVocab` — Kontext und Vokabular
  kosten **nichts** im Backbone; sie kommen getrennt hinzu.
* `ladder_*` — die Kostentabelle der Zieldefinition für `d = 64` und `K = 4`.

Für den konkreten Größenkonstruktor zählen wir zusätzlich Embedding,
Readout und zwei gemeinsame Zellparameter. Kontextabhängige Aktivierungen
und optionale Attention-Parameter liegen außerhalb dieser Zählung.
Lineare Rechenkomplexität ist außerdem kein Nachweis für linear wachsende
Modellqualität.
-/
import Mathlib
import Token.Complexity.Parameters
import Token.Complexity.Operations

namespace NERVA.Token

/-- Die sechs Grundvariablen `M(N, L, d, K, C, V)` der Zieldefinition. -/
structure ModelSize where
  /-- `N`: Anzahl der Neuronen. -/
  neurons : ℕ
  /-- `L`: Anzahl der Schichten bzw. Blöcke. -/
  layers : ℕ
  /-- `d`: Verbindungen pro Neuron. -/
  degree : ℕ
  /-- `K`: interne Berechnungsschritte pro Token. -/
  steps : ℕ
  /-- `C`: Kontextlänge. -/
  contextLength : ℕ
  /-- `V`: Vokabulargröße. -/
  vocabSize : ℕ
  deriving DecidableEq

/-- Synapsengewichte des Backbones: `P_synapses = N · d`. -/
def ModelSize.synapses (m : ModelSize) : ℕ := m.neurons * m.degree

/-- Kantenoperationen des Backbones pro Token: `C_backbone = N · d · K`. -/
def ModelSize.backboneOps (m : ModelSize) : ℕ := m.synapses * m.steps

/-- Neuron-Updates pro Token: jedes Neuron wird pro Schritt einmal aktualisiert. -/
def ModelSize.neuronUpdates (m : ModelSize) : ℕ := m.neurons * m.steps

/-- Schichtbreite für gültige Größen und Indizes. Die beiden Endschichten
erhalten je ein zusätzliches Neuron vor der Restverteilung. -/
def ModelSize.layerWidth (m : ModelSize) (index : ℕ) : ℕ :=
  let remaining := m.neurons - m.layers - 2
  1 + (if index = 0 ∨ index = m.layers - 1 then 1 else 0) +
    remaining / m.layers + (if index < remaining % m.layers then 1 else 0)

/-- The extra slot assigned by the remainder rule can equivalently be
computed by shifting the numerator of the layer's quotient. -/
theorem ModelSize.layerWidth_eq_shifted_div (m : ModelSize) (index : ℕ)
    (hi : index < m.layers) :
    m.layerWidth index = 1 + (if index = 0 ∨ index = m.layers - 1 then 1 else 0) +
      (m.neurons - m.layers - 2 + (m.layers - 1 - index)) / m.layers := by
  have hoff : m.layers - 1 - index < m.layers := by omega
  unfold ModelSize.layerWidth
  rw [Nat.add_div (by omega : 0 < m.layers), Nat.div_eq_of_lt hoff,
    Nat.mod_eq_of_lt hoff, add_zero]
  have h : m.layers ≤ (m.neurons - m.layers - 2) % m.layers + (m.layers - 1 - index) ↔
      index < (m.neurons - m.layers - 2) % m.layers := by omega
  rw [if_congr h rfl rfl, Nat.add_assoc]

/-- At fixed layer count each layer's allocation is monotone in total neurons. -/
theorem ModelSize.layerWidth_mono (m : ModelSize) (index n : ℕ)
    (hi : index < m.layers) (hn : m.neurons ≤ n) :
    m.layerWidth index ≤ ({m with neurons := n} : ModelSize).layerWidth index := by
  rw [layerWidth_eq_shifted_div m index hi,
    layerWidth_eq_shifted_div {m with neurons := n} index hi]
  apply Nat.add_le_add_left
  apply Nat.div_le_div_right
  change m.neurons - m.layers - 2 + (m.layers - 1 - index) ≤
    n - m.layers - 2 + (m.layers - 1 - index)
  omega

/-- Standardparameter des Größenkonstruktors inklusive Embedding, Readout
und der gemeinsamen Memory- und Bias-Parameter. -/
def ModelSize.tokenParameters (m : ModelSize) : ℕ :=
  m.synapses + m.vocabSize * (m.layerWidth 0 + m.layerWidth (m.layers - 1) + 1) + 2

/-- The total parameter count used by the budget search is monotone in
neuron count when the remaining five size variables are fixed. -/
theorem ModelSize.tokenParameters_mono (m : ModelSize) (n : ℕ)
    (hl : 2 ≤ m.layers) (hn : m.neurons ≤ n) :
    m.tokenParameters ≤ ({m with neurons := n} : ModelSize).tokenParameters := by
  unfold ModelSize.tokenParameters ModelSize.synapses
  apply Nat.add_le_add_right
  apply Nat.add_le_add (Nat.mul_le_mul_right _ hn)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact Nat.add_le_add (m.layerWidth_mono 0 n (by omega) hn)
    (m.layerWidth_mono (m.layers - 1) n (by omega) hn)

/-- Weitere Ausführungsschritte verwenden dieselben trainierbaren Parameter. -/
theorem ModelSize.tokenParameters_withSteps (m : ModelSize) (steps : ℕ) :
    ({m with steps := steps} : ModelSize).tokenParameters = m.tokenParameters := rfl

/-- Das Kontextlimit ändert die Parameter des Standardmodells nicht. -/
theorem ModelSize.tokenParameters_withContext (m : ModelSize) (context : ℕ) :
    ({m with contextLength := context} : ModelSize).tokenParameters = m.tokenParameters := rfl

/-- Skaliert die Neuronenanzahl um den Faktor `c` und lässt alles andere fest. -/
def ModelSize.withNeurons (c : ℕ) (m : ModelSize) : ModelSize :=
  { m with neurons := c * m.neurons }

/-- Ein zusätzliches Vokabelzeichen benötigt genau seine Embedding- und
Ausgabegewichte sowie einen Bias. -/
theorem ModelSize.tokenParameters_succVocab (m : ModelSize) :
    ({m with vocabSize := m.vocabSize + 1} : ModelSize).tokenParameters =
      m.tokenParameters + m.layerWidth 0 + m.layerWidth (m.layers - 1) + 1 := by
  simp only [ModelSize.tokenParameters, ModelSize.layerWidth, ModelSize.synapses]
  ring

/-- Ersetzt die Kontextlänge. -/
def ModelSize.withContext (c : ℕ) (m : ModelSize) : ModelSize :=
  { m with contextLength := c }

/-- Ersetzt die Vokabulargröße. -/
def ModelSize.withVocab (v : ℕ) (m : ModelSize) : ModelSize :=
  { m with vocabSize := v }

/-- `P_synapses = O(N·d)`. -/
theorem ModelSize.synapses_eq (m : ModelSize) : m.synapses = m.neurons * m.degree := rfl

/-- `C_backbone = O(N·d·K)`. -/
theorem ModelSize.backboneOps_eq (m : ModelSize) :
    m.backboneOps = m.neurons * (m.degree * m.steps) := by
  simp only [ModelSize.backboneOps, ModelSize.synapses]
  ring

/-- **Linear in `N`.** Bei festem `d` wächst die Zahl der Synapsengewichte linear
mit der Neuronenanzahl. -/
theorem ModelSize.synapses_withNeurons (c : ℕ) (m : ModelSize) :
    (m.withNeurons c).synapses = c * m.synapses := by
  simp only [ModelSize.withNeurons, ModelSize.synapses]
  ring

/-- **Linear in `N`.** Bei festem `d` und `K` wächst der Rechenaufwand des Backbones
linear mit der Neuronenanzahl. -/
theorem ModelSize.backboneOps_withNeurons (c : ℕ) (m : ModelSize) :
    (m.withNeurons c).backboneOps = c * m.backboneOps := by
  simp only [ModelSize.withNeurons, ModelSize.backboneOps, ModelSize.synapses]
  ring

/-- **Linear in `N`.** Auch die Neuron-Updates wachsen linear mit `N`. -/
theorem ModelSize.neuronUpdates_withNeurons (c : ℕ) (m : ModelSize) :
    (m.withNeurons c).neuronUpdates = c * m.neuronUpdates := by
  simp only [ModelSize.withNeurons, ModelSize.neuronUpdates]
  ring

/-- Die Synapsenzahl stimmt mit der bestehenden Zählung überein — keine zweite
Zählung. -/
theorem ModelSize.synapses_eq_connectionCount (m : ModelSize) (a : Architecture)
    (hN : neuronCount a = m.neurons) (hd : a.connectionsPerNeuron = m.degree) :
    connectionCount a = m.synapses := by
  unfold connectionCount
  rw [hN, hd]
  rfl

/-- Die Kantenoperationen stimmen mit der bestehenden Zählung überein. -/
theorem ModelSize.backboneOps_eq_signalOperations (m : ModelSize) (a : Architecture)
    (hN : neuronCount a = m.neurons) (hd : a.connectionsPerNeuron = m.degree)
    (hK : a.stepsPerToken = m.steps) :
    signalOperations a = m.backboneOps := by
  unfold signalOperations connectionCount
  rw [hN, hd, hK]
  rfl

/-- **Kontext kostet nichts im Backbone.** Die Kontextverarbeitung kommt getrennt
hinzu; ihre Architektur ist noch offen. -/
theorem ModelSize.backboneOps_withContext (c : ℕ) (m : ModelSize) :
    (m.withContext c).backboneOps = m.backboneOps := rfl

/-- **Vokabular kostet nichts im Backbone.** Embeddings und Ausgabeschicht kommen
getrennt hinzu. -/
theorem ModelSize.backboneOps_withVocab (v : ℕ) (m : ModelSize) :
    (m.withVocab v).backboneOps = m.backboneOps := rfl

/-- Kostentabelle der Zieldefinition, erste Stufe: 1.000 Neuronen. -/
theorem ladder_1000 (m : ModelSize) (hN : m.neurons = 1000) (hd : m.degree = 64)
    (hK : m.steps = 4) :
    m.synapses = 64000 ∧ m.backboneOps = 256000 := by
  simp only [ModelSize.synapses, ModelSize.backboneOps, hN, hd, hK]
  decide

/-- Kostentabelle der Zieldefinition, zweite Stufe: 100.000 Neuronen. -/
theorem ladder_100000 (m : ModelSize) (hN : m.neurons = 100000) (hd : m.degree = 64)
    (hK : m.steps = 4) :
    m.synapses = 6400000 ∧ m.backboneOps = 25600000 := by
  simp only [ModelSize.synapses, ModelSize.backboneOps, hN, hd, hK]
  decide

/-- Kostentabelle der Zieldefinition, dritte Stufe: 1 Mio. Neuronen. -/
theorem ladder_1000000 (m : ModelSize) (hN : m.neurons = 1000000) (hd : m.degree = 64)
    (hK : m.steps = 4) :
    m.synapses = 64000000 ∧ m.backboneOps = 256000000 := by
  simp only [ModelSize.synapses, ModelSize.backboneOps, hN, hd, hK]
  decide

/-- Kostentabelle der Zieldefinition, vierte Stufe: 10 Mio. Neuronen. -/
theorem ladder_10000000 (m : ModelSize) (hN : m.neurons = 10000000) (hd : m.degree = 64)
    (hK : m.steps = 4) :
    m.synapses = 640000000 ∧ m.backboneOps = 2560000000 := by
  simp only [ModelSize.synapses, ModelSize.backboneOps, hN, hd, hK]
  decide

/-- Kostentabelle der Zieldefinition, fünfte Stufe: 100 Mio. Neuronen. -/
theorem ladder_100000000 (m : ModelSize) (hN : m.neurons = 100000000) (hd : m.degree = 64)
    (hK : m.steps = 4) :
    m.synapses = 6400000000 ∧ m.backboneOps = 25600000000 := by
  simp only [ModelSize.synapses, ModelSize.backboneOps, hN, hd, hK]
  decide

end NERVA.Token
