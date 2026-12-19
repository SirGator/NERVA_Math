import Token.Neurons.StateTransitions
import Token.Routing.Gating
import Token.Execution.Termination
import Token.Complexity.Parameters
import Token.Complexity.Operations
import Token.Scaling.LoopGain

/-!
# NERVA Token — mathematische Grundlage

Ergänzt die bestehende `NERVA`-Bibliothek um die **diskrete** Sicht auf die
Token-Verarbeitung. Bestehende Definitionen (`decayTowards`, `decayFactor`,
`Weight`, `Polarity`) werden wiederverwendet; es gibt keine zweite Neuronenphysik
und keine eigene Iterationsdefinition.

* `Token.Neurons.StateTransitions` — diskreter Übergang `Φ`, Kontraktion, Splitting.
* `Token.Routing.Gating` — weiche Routing-Gates und ihre Schranken.
* `Token.Execution.Termination` — hartes Schrittlimit in allen Modi.
* `Token.Complexity.Parameters` — Parameterzahl unabhängig von der Schrittzahl.
* `Token.Complexity.Operations` — Rechenaufwand pro Token (Plan §13).
* `Token.Scaling.LoopGain` — Gewichtsschranke und gemeinsame Gewichtsskalierung.
-/
