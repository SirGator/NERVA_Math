# Untersuchungen

Jede begonnene oder abgeschlossene Untersuchung des Forschungsbereichs erhält
eine eindeutige ID `LR-####` und einen Bericht in diesem Ordner. Die
Berichte sind der eigentliche Forschungstext; die Lean-Module sind die
maschinelle Fassung.

## Index

| ID | Titel | Sollzustände | Modul | Zustand |
|---|---|---|---|---|
| `LR-0001` | Der mechanismusunabhängige Rahmen | alle | `Research.Framework` | abgeschlossen |
| `LR-0002` | Die Spezifikation von G0–G7 | alle | `Research.Goals` | abgeschlossen |
| `LR-0003` | Gegenbeispiele: welche Systeme die Ziele *nicht* erfüllen | alle | `Research.Counterexamples` | abgeschlossen |
| `LR-0004` | Notwendige Bedingungen der Sollzustände | G0–G7 | `Research.Necessary` | abgeschlossen |
| `LR-0005` | Der erste Meilenstein: zwei Assoziationen | G0, G1, G2, G3, G5 | `Research.Model.TwoAssociation` | abgeschlossen |
| `LR-0006` | Abhängigkeiten zwischen den Sollzuständen | alle | `Research.Dependencies` | abgeschlossen |
| `LR-0007` | Stärkeres G1 und die Bindung der Schwellen | G1, G6 | — | **offen** |
| `LR-0008` | Übertragung des Meilensteins auf die weiche Landung | G0, G2, G3, G5 | `Research.Model.SoftLanding` | abgeschlossen |
| `LR-0009` | Die Brücke zur Bibliotheksverifikation | G0, G2 | `Research.NERVALink` | abgeschlossen |
| `LR-0010` | Sequenzieller Erwerb und gemeinsamer Abruf | G1, G2, G3, G5 | `Research.Model.Sequential` | abgeschlossen |
| `LR-0011` | Der Erhaltungshorizont: unausweichliches Vergessen | G2, G5 | `Research.Model.Horizon` | abgeschlossen |
| `LR-0012` | Die Kopplung der Lernkanäle | G3, G5 | `Research.Model.Coupling` | abgeschlossen |

## Vorlage

Jeder Bericht folgt derselben Gliederung (SPEC §6):

1. **Forschungsfrage**
2. **Motivation**
3. **Bezug zu den Sollzuständen G0–G7**
4. **Verwendete Ausgangsdefinitionen**
5. **Annahmen und Einschränkungen**
6. **Hypothesen**
7. **Mathematische Herleitung**
8. **Lean-Definitionen und Beweise**
9. **Gegenbeispiele**
10. **Ergebnisse**
11. **Fehlgeschlagene Ansätze**
12. **Bedeutung für NERVA**
13. **Offene Fragestellungen**
14. **Empfohlene nächste Schritte**
15. **Referenzierte Quellcodeversionen**

Negative Ergebnisse werden genauso festgehalten wie positive — Abschnitt 11 ist
kein Optionalteil.

## Zustandsbegriffe

| Zustand | Bedeutung |
|---|---|
| **abgeschlossen** | die Fragestellung ist beantwortet; alle Beweise sind von Lean geprüft |
| **begonnen** | die Arbeit ist im Gange; offene Ziele sind ausdrücklich benannt |
| **offen** | nur der Plan liegt vor |
