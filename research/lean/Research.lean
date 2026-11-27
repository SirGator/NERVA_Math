/-
# NERVA Research — Wurzelmodul

Der Forschungsbereich von NERVA (`NERVA_lean/research/`) ist ein eigenständiges
Lean-Modul. Dieses Wurzelmodul führt alle Forschungsteile zusammen, damit
`lake build Research` den gesamten Bereich übersetzt und prüft.

| Modul | Inhalt |
|---|---|
| `Research.Framework` | der mechanismus-unabhängige Rahmen (System, `run`, `Reachable`, `LocalRule`) |
| `Research.Goals` | die formalen Sollzustände G0–G7 und die Meilenstein-Prädikate |
| `Research.Dependencies` | bewiesene Abhängigkeiten zwischen den Sollzuständen |
| `Research.Necessary` | notwendige Bedingungen und Unmöglichkeitsaussagen |
| `Research.Counterexamples` | explizite Gegenbeispiele zu widerlegten Hypothesen |
| `Research.Model.TwoAssociation` | das Zwei-Assoziations-Modell und der erste Meilenstein |
| `Research.Model.SoftLanding` | die Übertragung des Meilensteins auf die weiche Landung der Bibliothek |
| `Research.NERVALink` | die Brücke zur vorhandenen NERVA-Verifikation |

Siehe `research/README.md`.
-/
import Research.Framework
import Research.Goals
import Research.Dependencies
import Research.Necessary
import Research.Counterexamples
import Research.Model.TwoAssociation
import Research.Model.SoftLanding
import Research.NERVALink
