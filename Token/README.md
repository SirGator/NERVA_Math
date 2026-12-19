# Token/ – mathematische Grundlage für NERVA Token

Lean-Bibliothek `Token` (registriert in `lakefile.lean`, gebaut mit `lake build Token`,
geprüft von `check.sh`). Sie ergänzt die bestehende Bibliothek `NERVA` um die
**diskrete** Sicht auf die Token-Verarbeitung und um den Lösungsraum des
Forschungsplans.

Grundsatz: **keine zweite Neuronenphysik, keine eigene Iteration.** Verwendet werden
`NERVA.decayTowards`, `NERVA.decayFactor`, `NERVA.Weight`, das gated Aggregat aus
`Token.Routing.Gating`, `execute` aus `Token.Execution.Termination` und
`Function.iterate` aus Mathlib. Neue Module bauen auf diesen Definitionen auf, statt
sie zu wiederholen.

| Datei | Inhalt |
| --- | --- |
| `Token.lean` | Wurzelmodul, importiert alle Teilmodule |
| `Foundations/MetaModel.lean` | `M = (G, S, F, R, P, L, D, H)`, allgemeine Neuronengleichung, Determinismus bei `σ = 0`, statisches Routing, Zustandslosigkeit, Rauschschranke, garantierte Terminierung |
| `Neurons/StateTransitions.lean` | `transition` = `decayTowards`; Fixpunkt, Kontraktion, Zeit-Splitting, `unroll_contract` über `k` Schritte, Stabilität |
| `Routing/Gating.lean` | weiche Gates in `[0,1]`, gated Aggregat, termweise Schranke, statisches Routing als Spezialfall |
| `Execution/Termination.lean` | hartes Schrittlimit in allen Modi (`execute_steps_le`), Fixed-Modus exakt am Limit |
| `Complexity/Parameters.lean` | Neuronen-, Verbindungs- und Parameterzahl; Parameterzahl unabhängig von der Schrittzahl |
| `Complexity/Operations.lean` | Neuron-Updates und Signaloperationen pro Token; Zahlen aus Plan §13 und §7; quadratisches Wachstum bei dichter Vernetzung |
| `Scaling/LoopGain.lean` | Budget der eingehenden Gewichte, Linearität der gemeinsamen Gewichtsskala, Schranke des Aggregats |
| `Stability/Contraction.lean` | Kontraktion der ganzen Schleife, geometrische Schranke über `k` Schritte, Konvergenz, Eindeutigkeit des Fixpunkts, `L_φ · ‖W‖ < 1` in der skalaren Fassung, Brücke zur bestehenden NERVA-Zelle |
| `Optimization/Pareto.lean` | Mehrziel-Bewertung (Plan §5): Dominanz, Pareto-Optimalität, Nichtleere der Pareto-Front |
| `Research/Variants.lean` | Variantenraum A–I (Plan §2) als Katalog mit `decide`-Beweisen für Länge, Vollständigkeit und Duplikatfreiheit |
| `Research/Series.lean` | Forschungsreihen R01–R15, Testaufgaben und mathematische Forschungsbereiche (Plan §4, §6) |

## Das gemeinsame Modell

Der Forschungsplan legt sich nicht auf eine Architektur fest, sondern beschreibt einen
Lösungsraum über ein gemeinsames Modell `M = (G, S, F, R, P, L, D, H)` mit der
allgemeinen Neuronengleichung

```
aᵢ⁽ᵏ⁾   = Σⱼ gⱼᵢ⁽ᵏ⁾ · wⱼᵢ · yⱼ⁽ᵏ⁾
sᵢ⁽ᵏ⁺¹⁾ = Fᵢ(sᵢ⁽ᵏ⁾, aᵢ⁽ᵏ⁾, x) + σᵢ · εᵢ⁽ᵏ⁾
yᵢ⁽ᵏ⁺¹⁾ = φᵢ(sᵢ⁽ᵏ⁺¹⁾)
```

`Foundations/MetaModel.lean` formalisiert genau das. Jede Variante des Plans ersetzt
eine Komponente, nicht das Modell: `σ = 0` macht die Verarbeitung deterministisch,
konstante Gates machen das Routing statisch, ein zustandsloser Übergang entfernt das
interne Gedächtnis. Die Aggregation ist das bestehende gated Aggregat, die
Terminierung ist `execute`, die Budgetschranke kommt aus `Scaling/LoopGain.lean` —
es gibt dafür keine zweite Definition.

Lernen (`L`) und strukturelle Entwicklung (`D`) wirken **zwischen** zwei Läufen, nicht
innerhalb eines Schritts (`step_withLearning`, `step_withDevelopment`).

## Zuordnung der Forschungsbereiche (Plan §9)

| Bereich | Stand in `Token` |
| --- | --- |
| Foundations | `Foundations/MetaModel.lean` |
| Neurons | `Neurons/StateTransitions.lean` |
| Topology | keine Datei: Schichtverbindungen sind Konstruktion (`NERVA/src/framework/layered`); der Graph steckt im Metamodell in `sources` |
| Recurrence | `Stability/Contraction.lean` zusammen mit `Neurons/StateTransitions.lean` |
| Routing | `Routing/Gating.lean` |
| Attention | offen |
| Memory | offen |
| Stochastic | Grundlagen in `Foundations/MetaModel.lean` (`σ`, `ε`, Determinismus, Rauschschranke) |
| Learning | offen — exakte Gradienten der Zellendynamik fehlen |
| Neurogenesis | offen |
| Plasticity | offen |
| Consolidation | offen — Phasen sind im Katalog, nicht formalisiert |
| Stability | `Stability/Contraction.lean`, `Scaling/LoopGain.lean` |
| Expressivity | offen |
| Complexity | `Complexity/Parameters.lean`, `Complexity/Operations.lean` |
| Scaling | `Scaling/LoopGain.lean`, Skalierungsstufe und quadratisches Wachstum in `Complexity/Operations.lean`; Schwellen, Lernraten und Routingfaktoren offen |
| Termination | `Execution/Termination.lean` |
| Optimization | `Optimization/Pareto.lean` — das Auswahlkriterium, nicht das Training |

## Zählungen des Plans

Die Zusammenfassung des Plans nennt 110 Varianten; die Tabellen in §2 listen
13 + 12 + 13 + 12 + 12 + 13 + 13 + 10 + 13 = **111**. Formalisiert ist der
Tabellenbestand (`variants_length`), nicht die Zahl aus der Zusammenfassung.

| Katalog | Anzahl | Beweis |
| --- | --- | --- |
| Varianten (A–I) | 111 | `variants_length`, `variants_complete`, `variants_nodup` |
| Forschungsreihen (R01–R15) | 15 | `researchSeries_length` |
| Mathematische Forschungsbereiche | 12 | `researchQuestions_length` |
| Testaufgaben | 12 | `testTasks_length` |
| Gemeinsames Framework | 1 | `MetaModel` |

## Forschungsablauf (Plan §10)

1. mathematische Definition einer Variante
2. Formalisierung und Prüfung in Lean
3. Implementierung im gemeinsamen Framework
4. kleine kontrollierte Experimente
5. statistische Auswertung über mehrere Seeds
6. Vergleich mit Referenzarchitekturen
7. Skalierung erfolgreicher Varianten
8. Untersuchung von Wechselwirkungen
9. optimierte Gesamtarchitektur

Der Plan verlangt ausdrücklich, auch **negative Ergebnisse** zu dokumentieren: Eine
Variante ohne messbaren Vorteil ist ein Ergebnis. `Research/Series.lean` enthält
deshalb keine Bewertung und keine Rangfolge.

## Aufteilung zwischen Lean und Rust (Plan §8)

| Lean (`NERVA_Math`) | Rust (`NERVA`, `Nerva_Tokens`) |
| --- | --- |
| Definitionen, Zustandsübergänge, Stabilitätsbedingungen, Terminierungsbeweise, Komplexitätsschranken, Skalierungsbedingungen | numerische Experimente, Trainingsdurchläufe, Architekturvergleiche, Neurogenese und Pruning, Geschwindigkeitsmessung, empirische Skalierungsgesetze |

Lean soll mathematisch ungünstige Varianten ausschließen; Rust zeigt, welche der
verbleibenden Varianten praktisch am besten funktionieren. Lean allein kann nicht
beweisen, welche Variante die beste Sprachqualität erreicht.

## Bewusst nicht angelegt

Bereiche, die hier **keine** Datei haben, sind entweder bereits in `src/NERVA`
abgedeckt oder noch offen:

- `Foundations/Graph`, `Foundations/SignalTypes`, `Foundations/StateSpace` — Graph,
  `Polarity` und Zustandsgrößen liegen in `src/NERVA/Core/Basic.lean` und
  `src/NERVA/Dynamics/`; der Graph des Metamodells ist `sources`.
- `Topology/*` — Schichtverbindungen sind Konstruktion, keine neue Mathematik.
- `Attention/*`, `Memory/*`, `Learning/*`, `Neurogenesis/*`, `Plasticity/*`,
  `Consolidation/*`, `Expressivity/*` — offene Forschungsfragen.
- `Routing/Sparsity`, `Complexity/Memory`, `Complexity/Reuse` — offen bzw. durch
  `Complexity/Parameters` und `Complexity/Operations` abgedeckt.
- `Scaling/*` — Budget, gemeinsame Gewichtsskala und quadratisches Wachstum sind
  bewiesen. Offen bleiben die Skalierung von Schwellen, Lernraten und
  Routingfaktoren.

Sobald eines dieser Themen wirklich formalisiert wird, bekommt es eine Datei hier;
leere Platzhalterordner werden nicht gepflegt.
