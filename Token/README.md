# Token/ – mathematische Grundlage für NERVA Token

Lean-Bibliothek `Token` (registriert in `lakefile.lean`, gebaut mit `lake build Token`,
geprüft von `check.sh`). Sie ergänzt die bestehende Bibliothek `NERVA` um die
**diskrete** Sicht auf die Token-Verarbeitung aus dem Architekturplan v0.1.

Grundsatz: **keine zweite Neuronenphysik, keine eigene Iteration.** Verwendet werden
`NERVA.decayTowards`, `NERVA.decayFactor`, `NERVA.Weight` und `Function.iterate` aus
Mathlib.

| Datei | Inhalt |
| --- | --- |
| `Token.lean` | Wurzelmodul, importiert alle Teilmodule |
| `Neurons/StateTransitions.lean` | `transition` = `decayTowards`; Fixpunkt, Kontraktion, Zeit-Splitting, `unroll_contract` über `k` Schritte, Stabilität |
| `Routing/Gating.lean` | weiche Gates in `[0,1]`, gated Aggregat, termweise Schranke, statisches Routing als Spezialfall |
| `Execution/Termination.lean` | hartes Schrittlimit in allen Modi (`execute_steps_le`), Fixed-Modus exakt am Limit |
| `Complexity/Parameters.lean` | Neuronen-, Verbindungs- und Parameterzahl; Parameterzahl unabhängig von der Schrittzahl |
| `Complexity/Operations.lean` | Neuron-Updates und Signaloperationen pro Token; Zahlen aus Plan §13 |
| `Scaling/LoopGain.lean` | Budget der eingehenden Gewichte, Linearität der gemeinsamen Gewichtsskala, Schranke des Aggregats |

## Bewusst nicht angelegt

Die Bereiche aus Plan §12, die hier **nicht** als eigene Dateien existieren, sind
entweder bereits in `src/NERVA` abgedeckt oder noch offen:

- `Foundations/Graph`, `Foundations/SignalTypes`, `Foundations/StateSpace` — Graph,
  `Polarity` und Zustandsgrößen liegen bereits in `src/NERVA/Core/Basic.lean` und
  `src/NERVA/Dynamics/`.
- `Topology/*` — Schichtverbindungen sind Konstruktion, keine neue Mathematik
  (siehe `NERVA/src/framework/layered`).
- `Neurons/Expressivity`, `Neurons/Differentiability`, `Training/*`, `Routing/Sparsity`,
  `Complexity/Memory`, `Complexity/Reuse` — offene Forschungsfragen bzw.
  bereits durch `Complexity/Parameters` und `Complexity/Operations` abgedeckt.
- `Scaling/*` — seit `Scaling/LoopGain.lean` teilweise abgedeckt: Budget und
  gemeinsame Gewichtsskala sind bewiesen. Offen bleiben die Skalierung von
  Schwellen, Lernraten und Routingfaktoren sowie die Kontraktion der ganzen
  Schleife (sie braucht die Zellendynamik aus `Neurons/StateTransitions`).

Sobald eines dieser Themen wirklich formalisiert wird, bekommt es eine Datei hier;
leere Platzhalterordner werden nicht gepflegt.
