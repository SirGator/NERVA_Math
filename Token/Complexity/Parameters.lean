/-
# NERVA Token — Parameterzahl

Der Architekturplan (§13) zählt Neuronen, Verbindungen und Parameter. Die zentrale
Forschungshypothese lautet: wiederverwendbare Neuronen brauchen bei gleicher
Qualität weniger Parameter. Diese Datei hält die Zählung fest und macht die
Unabhängigkeit der Parameterzahl von der Zahl der internen Schritte explizit.

Zentrale Sätze:

* `parameterCount_eq_connectionCount` — ein Parameter pro Verbindung.
* `parameterCount_ne_steps` — die Parameterzahl hängt **nicht** von
  `stepsPerToken` ab; mehr Schritte kosten Rechenzeit, keine Parameter.
* `neuronCount_le_neuronUpdates` — bei mindestens einem Schritt wird jedes Neuron
  tatsächlich wiederverwendet.
-/
import Mathlib

namespace NERVA.Token

/-- Architekturgröße eines geschichteten Token-Modells. -/
structure Architecture where
  /-- Anzahl der Schichten. -/
  layers : ℕ
  /-- Neuronen pro Schicht. -/
  neuronsPerLayer : ℕ
  /-- Ausgehende Verbindungen pro Neuron. -/
  connectionsPerNeuron : ℕ
  /-- Interne Berechnungsschritte pro Token. -/
  stepsPerToken : ℕ

/-- Anzahl der Neuronen. -/
def neuronCount (a : Architecture) : ℕ := a.layers * a.neuronsPerLayer

/-- Anzahl der Verbindungen. -/
def connectionCount (a : Architecture) : ℕ := neuronCount a * a.connectionsPerNeuron

/-- Anzahl der Parameter: eine Gewichtsmagnitude pro Verbindung. -/
def parameterCount (a : Architecture) : ℕ := connectionCount a

/-- Neuron-Updates pro Token: jedes Neuron wird pro Schritt einmal aktualisiert. -/
def neuronUpdates (a : Architecture) : ℕ := neuronCount a * a.stepsPerToken

/-- Ein Parameter pro Verbindung. -/
theorem parameterCount_eq_connectionCount (a : Architecture) :
    parameterCount a = connectionCount a := rfl

/-- **Wiederverwendung.** Die Parameterzahl ist unabhängig von der Zahl der internen
Schritte — dieselben Gewichte werden in jedem Schritt erneut benutzt. -/
theorem parameterCount_ne_steps (a : Architecture) :
    parameterCount a = a.layers * a.neuronsPerLayer * a.connectionsPerNeuron := rfl

/-- Bei mindestens einem Schritt wird jedes Neuron mindestens einmal aktualisiert. -/
theorem neuronCount_le_neuronUpdates (a : Architecture) (h : 0 < a.stepsPerToken) :
    neuronCount a ≤ neuronUpdates a := by
  have h1 : 1 ≤ a.stepsPerToken := h
  calc neuronCount a = neuronCount a * 1 := (Nat.mul_one _).symm
    _ ≤ neuronCount a * a.stepsPerToken := Nat.mul_le_mul_left _ h1

end NERVA.Token
