# Wechselwirkungen zwischen Mechanismen

Dieser Ordner untersucht, wie sich **mehrere Regeln gemeinsam** verhalten —
nicht jede für sich. Das ist der zentrale offene Punkt des Forschungsbereichs:
bisher wurde jede Regel isoliert formalisiert (`Research.NERVALink`,
`Research.Model.SoftLanding`), die Bibliothek kombiniert aber mehrere.

## Die beteiligten Mechanismen der NERVA-Bibliothek

| Mechanismus | Ort | Formale Entsprechung | isoliert untersucht |
|---|---|---|---|
| STDP-Kern | `pair_stdp.rs` | `NERVA.windowMaskReal` | ja (Bibliothek) |
| glattes Homöostase-Gate | `homeostasis.rs` | `NERVA.softUpdate` | ja |
| weiche Landung / Gewichtsschranken | `learning/bounds.rs` | `NERVA.softUpdate`, `NERVA.WeightBounds` | ja |
| Wettbewerb / effektives Budget | `competition.rs` | `Research.Model.SoftLanding` | ja |
| Dämpfung | `decay.rs` | `NERVA.decayFactor` | ja |
| BCM-artige Regel des TAM-Modells | nur Forschung | `Research.Tam.State.delta` | ja |

## Offene Wechselwirkungsfragen

| ID | Frage | Bezug | Meilenstein |
|---|---|---|---|
| W-1 | Erhalten sich die Gewichtsschranken, wenn *alle* Regeln zusammen wirken? | G0 | M3.1 |
| W-2 | Kann die Dämpfung einen gelernten Kanal unter die Schwelle `d` drücken? Wann genau? | G2 | M3.1 |
| W-3 | Konkurrieren zwei Kanäle um ein gemeinsames Budget? Ist das mit G3/G5 verträglich? | G3, G5 | M3.1 |
| W-4 | Ist das Homöostase-Gate mit der weichen Landung redundant oder komplementär? | G0, G2 | M3.1 |
| W-5 | Kann die Reihenfolge der Regeln in einem Schritt das Ergebnis verändern? (Nichtkommutativität) | alle | M3.1 |
| W-6 | Führt die Kombination zu einem Fixpunkt oder zu einem Zyklus? | G0 | M1.2, M3.1 |

## Methodik

1. **Erst einzeln, dann gemeinsam.** Die Regeln werden zuerst einzeln
   formalisiert (wie bisher) und danach in einem gemeinsamen `advance`
   zusammengeführt.
2. **Interferenz wird quantifiziert.** Für jede Kombination wird gefragt: Wie
   groß ist die Abweichung des gemeinsamen Ergebnisses vom isolierten? Eine
   qualitative Aussage („die Regeln stören sich") genügt nicht.
3. **Kopplung an die Sollzustände.** Jede Wechselwirkungsfrage wird einem
   Sollzustand zugeordnet. Wechselwirkungen ohne Bezug zu G0–G7 sind nach
   SPEC §8 zu vermeiden.
4. **Keine Ersetzung der Einzelanalysen.** Eine gemeinsame Analyse ersetzt
   die isolierten Beweise nicht; sie ergänzt sie um die Interferenz.

## Bisheriger Stand

Die einzige bereits formalisierte Wechselwirkung ist die **Wiederherstellung
der Nicht-Beeinträchtigung fremder Kanäle** unter der weichen Landung
(`softUpdate_at_zero_nonpos` in `Research.Model.SoftLanding`): ohne Lerndruck
bleibt das Gewicht eines Kanals unverändert. Das ist die Grundlage der
Kreuzrede-Ausschlüsse in `Selectivity`.

Alles Weitere ist offen und in [`../ROADMAP.md`](../ROADMAP.md) unter M3.1
verortet.
