/-
# NERVA Token — Rechenaufwand pro Token

Der Architekturplan (§13) zählt die Operationen pro Token. Der Aufwand skaliert mit
den internen Schritten, die Parameterzahl nicht (siehe `Complexity/Parameters`).

Zentrale Sätze:

* `operations_zero_without_steps` — ohne Schritte entfällt die gesamte Arbeit.
* `example_neurons`, `example_connections`, `example_updates`,
  `example_signal_operations` — die Zahlen des Plans für `8 × 512 × 64` mit `4`
  Schritten: 4096 Neuronen, 262144 Verbindungen, 16384 Neuron-Updates und
  1048576 Signaloperationen pro Token.

Die Zählung ist bewusst vereinfacht (vollständige Aktivierung in jedem Schritt,
ohne Embeddings, Attention, zusätzliche Zustandsoperationen und Trainingskosten)
und keine FLOP-Schätzung.
-/
import Mathlib
import Token.Complexity.Parameters

namespace NERVA.Token

/-- Signaloperationen pro Token: jede Verbindung wird pro Schritt einmal ausgewertet. -/
def signalOperations (a : Architecture) : ℕ := connectionCount a * a.stepsPerToken

/-- Ohne interne Schritte gibt es weder Neuron-Updates noch Signaloperationen. -/
theorem operations_zero_without_steps (a : Architecture) (h : a.stepsPerToken = 0) :
    neuronUpdates a = 0 ∧ signalOperations a = 0 := by
  simp [neuronUpdates, signalOperations, h]

/-- Die Beispielkonfiguration aus Plan §13. -/
def planExample : Architecture := ⟨8, 512, 64, 4⟩

theorem example_neurons : neuronCount planExample = 4096 := by decide

theorem example_connections : connectionCount planExample = 262144 := by decide

theorem example_updates : neuronUpdates planExample = 16384 := by decide

theorem example_signal_operations : signalOperations planExample = 1048576 := by decide

/-- Die Skalierungsstufe aus Plan §7: 1000 Neuronen, 32 ausgehende Verbindungen pro
Neuron, 4 interne Schritte. -/
def scalingExample : Architecture := ⟨1, 1000, 32, 4⟩

theorem scaling_neurons : neuronCount scalingExample = 1000 := by decide

theorem scaling_connections : connectionCount scalingExample = 32000 := by decide

theorem scaling_updates : neuronUpdates scalingExample = 4000 := by decide

theorem scaling_signal_operations : signalOperations scalingExample = 128000 := by decide

/-- **Quadratisches Wachstum.** Bei vollständig dichter Vernetzung wächst die
Verbindungszahl quadratisch mit der Neuronenzahl — der Grund für dünn besetzte
Verbindungen (Plan §2, A8 und I12). -/
theorem connectionCount_dense (a : Architecture) (h : a.connectionsPerNeuron = neuronCount a) :
    connectionCount a = neuronCount a ^ 2 := by
  unfold connectionCount
  rw [h, sq]

end NERVA.Token
