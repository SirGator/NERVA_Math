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

Die Zieldefinition nennt zusätzlich Kontextverarbeitung, Embeddings und
Ausgabeschicht. Deren Kosten hängen von der noch offenen Kontextarchitektur ab
und stehen deshalb nicht in dieser Datei. Lineare Rechenkomplexität ist außerdem
kein Nachweis für linear wachsende Modellqualität.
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

/-- Skaliert die Neuronenanzahl um den Faktor `c` und lässt alles andere fest. -/
def ModelSize.withNeurons (c : ℕ) (m : ModelSize) : ModelSize :=
  { m with neurons := c * m.neurons }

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
