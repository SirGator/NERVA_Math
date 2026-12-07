# NERVA Knowledge v0.10

Lean-4-/Mathlib-Wissensbibliothek für die formale Prüfung von NERVA-Modellen.

## Umfang

- 435 Fachmodule (46 neu).
- 2850 katalogisierte Top-Level-Deklarationen (186 neu).
- 1500 Theorem-/Lemma-Deklarationen mit ungetesteten Beweisentwürfen.
- 1001 Definitionen/Strukturen/Modelle.
- 349 als Prop definierte offene Aussagen.
- 11344 Zeilen in Fachmodulen; 73 Quellenverweise.

## Ordner

| Bereich | Deklarationen | Neu in v0.10 |
|---|---:|---:|
| Foundations | 164 | 9 |
| Mathematics | 454 | 30 |
| ComputerScience | 222 | 12 |
| ArtificialIntelligence | 294 | 18 |
| Neurobiology | 717 | 56 |
| Intelligence | 197 | 12 |
| Consciousness | 183 | 13 |
| Emergence | 156 | 13 |
| CrossDomain | 280 | 17 |
| Counterexamples | 115 | 2 |
| OpenProblems | 68 | 4 |

## Nutzen aus NERVA Lean

Die Lean-Quellen liegen unter [`lean/`](lean/). Der [Modulindex](INDEX.md)
verweist direkt auf die Quelldateien. Führe die folgenden Befehle in der
Wurzel von `NERVA_lean` aus.

```bash
lake build Knowledge:elabArts NERVAKnowledge:elabArts
lake test
```

`import Knowledge` lädt 347 mit Lean und Mathlib 4.36.0 geprüfte Fachmodule.
Für eine Prüfung der Gewichtsregel genügt `import NERVAKnowledge`.
Die Bibliothek unterstützt auch gezielte Importe wie
`import Knowledge.Foundations.Systems`.

[`lean/KnowledgeDrafts.lean`](lean/KnowledgeDrafts.lean) hält die übrigen 88 Fachmodule aus v0.10 bereit. Sie haben
noch Syntax-, Typ- oder Beweisfehler beziehungsweise hängen von einem solchen
Modul ab. Der gemeinsame Stand lässt sich gezielt mit
`lake build KnowledgeDrafts:elabArts` diagnostizieren. Um einen Entwurf zu
übernehmen, zuerst das Fachmodul einzeln prüfen, dann seinen Import von
`KnowledgeDrafts.lean` nach `Knowledge.lean` verschieben und `lake test` ausführen.

Die Zahlen oben und die Statusfelder des Katalogs beschreiben den gelieferten
v0.10-Entwurf. Als `Prop` definierte offene Aussagen bleiben Forschungsfragen.
Quellenangaben bezeichnen thematische Bezugspunkte. Die aktuellen Prüfungen
bestätigen die formalen Aussagen in der jeweiligen Modellierung.

`INDEX.md`, `catalog/statements.json`, `catalog/statements.csv`, `catalog/stats.json`,
`SOURCES.md`, `CHANGELOG.md` und `RESEARCH_GUIDE.md` dokumentieren die Sammlung.
