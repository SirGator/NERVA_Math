# Spezifikationen der funktionalen Sollzustände

Dieser Ordner enthält die *formale* Spezifikation der Sollzustände G0–G20 und
der Meilenstein-Prädikate. Die verbindliche, ausführliche Fassung steht in

* [`../GOALS.md`](../GOALS.md) — der Katalog mit Bedeutung, Geltungsbereich,
  Erfolgskriterien, Annahmen, Nichtentartung und Robustheit;
* [`../lean/Research/Goals.lean`](../lean/Research/Goals.lean) — die
  Grunddefinitionen. Für die Erweiterungen gelten die in der Tabelle zugeordneten Module.

Dieser Ordner hält die **Zuordnung** zwischen Spezifikation, Lean-Modul und
Untersuchung fest.

## Zuordnungstabelle

| Spezifikation | Lean-Definition | Modul | Untersuchung | Zustand |
|---|---|---|---|---|
| S-G0 Stabilität | `G0` | `Research.Goals` | `LR-0002` | abgeschlossen |
| S-G1 Repräsentation | `G1`, `G1Witness`, `System.Separates` | `Research.Goals` | `LR-0002` | abgeschlossen |
| S-G2 Gedächtnis | `G2`, `G2Witness` | `Research.Goals` | `LR-0002` | abgeschlossen |
| S-G3 Assoziation | `G3`, `G3Witness` | `Research.Goals` | `LR-0002` | abgeschlossen |
| S-G4 Vorhersage | `G4`, `G4Witness` | `Research.Goals` | `LR-0002` | abgeschlossen |
| S-G5 Kontinuierliches Lernen | `G5`, `G5Witness` | `Research.Goals` | `LR-0002` | abgeschlossen |
| S-G6 Generalisierung | `G6`, `G6Witness`, `System.CloserTo` | `Research.Goals` | `LR-0002` | abgeschlossen |
| S-G7 Rekombination | `G7`, `G7Witness` | `Research.Goals` | `LR-0002` | abgeschlossen |
| S-M1 Akquisition | `Acquisition` | `Research.Goals` | `LR-0005` | abgeschlossen |
| S-M2 Erhaltung | `Retention` | `Research.Goals` | `LR-0005` | abgeschlossen |
| S-M3 Selektivität | `Selectivity` | `Research.Goals` | `LR-0005` | abgeschlossen |
| S-M4 Stabilität | `Stability` | `Research.Goals` | `LR-0005` | abgeschlossen |
| S-M5 Lokalität | `Locality` | `Research.Goals` | `LR-0005` | abgeschlossen |
| S-G1′ zuverlässige Trennung | `G1strong`, `G1after` | `Research.GoalsStrong` | [LR-0007](../investigations/LR-0007.md) | Verhältnis zu G1 bewiesen |
| S-G6′ stabile Übertragung | `G6stable` | `Research.GoalsStrong` | [LR-0007](../investigations/LR-0007.md) | Folgerungen bewiesen |
| S-J gemeinsamer Erwerb | `JointLearning`, `Recoverable` | `Research.Integration.JointReachability` | [LR-0061](../investigations/LR-0061.md) | Kriterium bewiesen |
| S-G8 Selektives Arbeitsgedächtnis | `G8` | `Research.Cognitive.WorkingMemory` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G9 Lernstabilität bei korrigierbarem Wissen | `G9` | `Research.Cognitive.Metaplasticity` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G10 Hierarchische Repräsentationen | `G10` | `Research.Cognitive.Composition` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G11 Abstraktion und Konzeptbildung | `G11` | `Research.Cognitive.Abstraction` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G12 Kausaler Wissenserwerb | `G12` | `Research.Cognitive.Causality` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G13 Selektive Aufmerksamkeit | `G13` | `Research.Cognitive.Attention` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G14 Intrinsische Exploration | `G14` | `Research.Cognitive.Curiosity` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G15 Zielbildung | `G15` | `Research.Cognitive.GoalFormation` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G16 Mehrstufige Handlungsplanung | `G16` | `Research.Cognitive.Planning` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G17 Logische Rekombination | `G17` | `Research.Cognitive.Composition` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G18 Selbstständige Fehlerkorrektur | `G18` | `Research.Cognitive.Metacognition` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G19 Erkennen eigener Wissenslücken | `G19` | `Research.Cognitive.Metacognition` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |
| S-G20 Funktionale Selbstorganisation | `G20` | `Research.Cognitive.Metacognition` | [LR-0061](../investigations/LR-0061.md) | Test spezifiziert |

## Regeln für Spezifikationen

1. Eine Spezifikation ist **mechanismusunabhängig**. Sie darf nur
   `Research.System` verwenden, keine STDP-Regel, keinen Neuronentyp, kein
   Gewicht, keine Netzwerkstruktur.
2. Jede Spezifikation benennt ihre **Nichtentartungsbedingungen** ausdrücklich
   (im Lean-Code als Felder der Zeugenstruktur).
3. Jede Spezifikation quantifiziert über `System.Reachable`, nicht über
   einzelne Testsequenzen.
4. Änderungen an einer Spezifikation sind eine **neue** Spezifikation (neue ID
   in dieser Tabelle), nicht eine stille Änderung. Grund: ein Beweis gegen die
   alte Fassung bleibt ein gültiger Befund über die alte Fassung.
5. Eine Spezifikation, die eine gewünschte Eigenschaft unmittelbar voraussetzt,
   ist zu verwerfen — das ist der direkte Verstoß gegen SPEC §4, Regel 3.
