import Token.Foundations.MetaModel
import Token.Foundations.Goal
import Token.Neurons.StateTransitions
import Token.Routing.Gating
import Token.Execution.Termination
import Token.Execution.Composition
import Token.Execution.NodeBudget
import Token.Execution.SequenceReplay
import Token.Composition.Fusion
import Token.Composition.Compression
import Token.Composition.AffineCompression
import Token.Composition.Selection
import Token.Memory.Diagonal
import Token.Memory.SynapticTrace
import Token.Memory.WriteStability
import Token.Memory.ContinuousDynamics
import Token.Memory.LocalWrite
import Token.Memory.WriteLimit
import Token.Memory.PredictedWrite
import Token.Memory.SilentTrace
import Token.Memory.ContextualGeneration
import Token.Memory.IntegratedOutput
import Token.Memory.FixedInput
import Token.Memory.DirectPorts
import Token.Memory.OutputSaturation
import Token.Memory.SlowInput
import Token.Memory.RelayPaths
import Token.Memory.SignalDelay
import Token.Memory.AnswerDelay
import Token.Memory.InputSensitivity
import Token.Memory.PairedSensitivity
import Token.Memory.Reverse
import Token.Memory.Window
import Token.Memory.Associative
import Token.Memory.Capacity
import Token.Memory.Delta
import Token.Memory.DeltaRead
import Token.Memory.OrderedRecall
import Token.Complexity.Parameters
import Token.Complexity.Operations
import Token.Complexity.GenerationProjection
import Token.Complexity.PackedContinuation
import Token.Complexity.BackwardScratch
import Token.Scaling.LoopGain
import Token.Scaling.ModelSize
import Token.Scaling.NeuronBudget
import Token.Scaling.DirectBudget
import Token.Scaling.BridgeBudget
import Token.Scaling.TissueBalance
import Token.Scaling.VocabularyBudget
import Token.Scaling.TrainingBudget
import Token.Stability.Contraction
import Token.Stability.ExcitationInhibition
import Token.Stability.IntervalMatrix
import Token.Stability.Continuous
import Token.Stability.Attention
import Token.Stability.SparseAttention
import Token.Stability.RestLogits
import Token.Stability.ContextPair
import Token.Stability.AssignmentSquare
import Token.Stability.Perturbation
import Token.Stability.HardRouting
import Token.Stability.SoftRouting
import Token.Optimization.Pareto
import Token.Research.Variants
import Token.Research.Series
import Token.Research.GroupRetention
import Token.Research.ReferenceSwitch
import Token.Research.OutputInteraction

/-!
# NERVA Token — mathematische Grundlage

Ergänzt die bestehende `NERVA`-Bibliothek um die **diskrete** Sicht auf die
Token-Verarbeitung. Bestehende Definitionen (`decayTowards`, `decayFactor`,
`Weight`, `Polarity`) werden wiederverwendet; es gibt keine zweite Neuronenphysik
und keine eigene Iterationsdefinition.

* `Token.Foundations.MetaModel` — das gemeinsame Modell `M = (G, S, F, R, P, L, D, H)`
  und die allgemeine Neuronengleichung des Forschungsplans.
* `Token.Foundations.Goal` — die Zieldefinition als Modellvertrag: Kontextfenster →
  nächstes Token, garantiert begrenzte interne Berechnung, keine autonome
  Aktivität, kein Lernen und keine Strukturänderung während der Inferenz.
* `Token.Neurons.StateTransitions` — diskreter Übergang `Φ`, Kontraktion, Splitting.
* `Token.Routing.Gating` — weiche Routing-Gates und ihre Schranken.
* `Token.Execution.Termination` — hartes Schrittlimit in allen Modi.
* `Token.Execution.Composition` — Zustand und Aufrufgrenze bedingter Komposition.
* `Token.Complexity.Parameters` — Parameterzahl unabhängig von der Schrittzahl.
* `Token.Complexity.Operations` — Rechenaufwand pro Token (Plan §13 und §7).
* `Token.Complexity.GenerationProjection` — gleiche Greedy-Ausgabe bei
  aufgeschobener Vokabularprojektion und Anzahl eingesparter Projektionen.
* `Token.Scaling.LoopGain` — Gewichtsschranke und gemeinsame Gewichtsskalierung.
* `Token.Scaling.ModelSize` — die Grundvariablen `M(N, L, d, K, C, V)` und die
  linearen Backbone-Kosten `O(N·d)` bzw. `O(N·d·K)`.
* `Token.Scaling.VocabularyBudget` — Vokabulargrenze und verbleibende BPE-Merges.
* `Token.Scaling.DirectBudget` — exakte Mindestgröße und Budgetgrenze für direkte Ports.
* `Token.Scaling.BridgeBudget` — notwendige Brücken und zulässige Quellmengen je Zielzelle.
* `Token.Scaling.TissueBalance` — Richtungsbilanz an inneren Grenzen und vier Gewebeformen.
* `Token.Scaling.NeuronBudget` — größte zulässige Neuronenzahl bei zwei Budgets.
* `Token.Stability.Contraction` — Kontraktion der ganzen Schleife, Eindeutigkeit des
  Fixpunkts, `L_φ · ‖W‖ < 1` in der skalaren Fassung.
* `Token.Stability.Continuous` — Gain-Schranken für glattes Routing, Tanh,
  den langsamen Zustand und das Update-Gate.
* `Token.Memory.Delta` — exakte Residualkorrektur und Stabilität
  bei gleichen Schreibfolgen im assoziativen Speicher.
* `Token.Memory.DeltaRead` — geometrische Schranke für den Anteil
  der Vorgeschichte am gemischten Readout nach gemeinsamen Schreibschritten.
* `Token.Memory.Window` — transponierte Cache-Updates und endlicher
  Rückwärtshorizont eines terminalen Cache-Signals.
* `Token.Stability.Attention` — Intervall- und Störungsschranken für
  kausale Softmax-Fenster und die Readout-Mischung.
* `Token.Stability.SparseAttention` — Randabstand für stabile Top-k-Auswahl
  und beliebig kleine Rangwechsel bei Gleichstand.
* `Token.Stability.ContextPair` — exakte Bedingung für zwei korrekte
  Kontextentscheidungen und Schranke für ihre gemeinsame Wahrscheinlichkeit.
* `Token.Stability.Perturbation` — Fehlerfortpflanzung über
  zeitabhängige Übergänge und lokale Schranken für Gewichtsabweichungen.
* `Token.Optimization.Pareto` — Mehrziel-Bewertung und Pareto-Optimalität.
* `Token.Research.Variants` — der Variantenraum des Forschungsplans (A–I).
* `Token.Research.Series` — Forschungsreihen, Testaufgaben und Forschungsfragen.
* `Token.Research.GroupRetention` — Grenzen für vollständige Gruppen bei festem Einzelerhalt.
* `Token.Research.ReferenceSwitch` — notwendige Unterscheidungen beim Wechsel des Bezugsnamens.
* `Token.Research.OutputInteraction` — scharfe Fehlerschranke für Ziffernwerte in zwei Lernwelten.
-/
