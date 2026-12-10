# Wechselwirkungen zwischen Mechanismen

Dieser Ordner untersucht, wie sich **mehrere Regeln gemeinsam** verhalten —
nicht jede für sich. Das ist der zentrale offene Punkt des Forschungsbereichs:
bisher wurde jede Regel isoliert formalisiert (`Research.NERVALink`,
`Research.Model.SoftLanding`), die Bibliothek kombiniert aber mehrere.

## Die beteiligten Mechanismen der NERVA-Bibliothek

| Mechanismus | Ort | Formale Entsprechung | isoliert untersucht |
|---|---|---|---|
| STDP-Kern | `pair_stdp.rs` | `NERVA.windowMaskReal` | ja (Bibliothek) |
| glattes Homöostase-Gate | `homeostasis.rs` | `NERVA.smoothGateRule` | ja |
| weiche Landung / Gewichtsschranken | `learning/bounds.rs` | `NERVA.softUpdate`, `NERVA.WeightBounds` | ja |
| Wettbewerb / effektives Budget | `competition.rs` | `Research.Model.PoolProjection` | ja |
| Dämpfung | `decay.rs` | `NERVA.decayFactor` | ja |
| BCM-artige Regel des TAM-Modells | nur Forschung | `Research.Tam.State.delta` | ja |
| postsynaptischer Antrieb (Kopplung der Kanäle) | nur Forschung | `Research.Tam.State.delta`, `Research.Tam.State.drive` | **ja** (`LR-0012`) |

## Offene Wechselwirkungsfragen

| ID | Frage | Bezug | Meilenstein |
|---|---|---|---|
| W-1 | Erhalten sich die Gewichtsschranken, wenn *alle* Regeln zusammen wirken? | G0 | LR-0015 für den eingehenden Pool bewiesen |
| W-2 | Kann die Dämpfung einen gelernten Kanal unter die Schwelle `d` drücken? Wann genau? | G2 | M3.1 |
| W-3 | Konkurrieren zwei Kanäle um ein gemeinsames Budget? Ist das mit G3/G5 verträglich? | G3, G5 | LR-0015 zeigt Interferenz innerhalb eines Pools. Lernen und Abruf im Netz offen |
| W-4 | Ist das Homöostase-Gate mit der weichen Landung redundant oder komplementär? | G0, G2 | M3.1 |
| W-5 | Kann die Reihenfolge der Regeln in einem Schritt das Ergebnis verändern? (Nichtkommutativität) | alle | M3.1 |
| W-6 | Führt die Kombination zu einem Fixpunkt oder zu einem Zyklus? | G0 | M1.2, M3.1 |
| W-7 | Wie stark koppelt der postsynaptische Antrieb die Lernkanäle? | G3, G5 | **beantwortet** (`LR-0012`) |
| W-8 | Wie lange hält ein gelernter Kanal die Depressionsschwelle? | G2, G5 | **beantwortet** (`LR-0011`) |

## Die quantifizierte Kopplung (`LR-0012`)

Die wichtigste bisher formalisierte Wechselwirkung ist die **Kopplung der
Lernkanäle über den postsynaptischen Antrieb**. Sie ist kein Konstruktionsfehler,
sondern eine *Eigenschaft* des Mechanismus — und sie ist quantitativ
bestimmt:

```text
drive(st, o) = traceA(st,o) · wA + traceB(st,o) · wB + d
deltaA       = eta · drive(st, o) · (traceA − theta)
```

Der Term `traceB(st,o) · wB` macht den Antrieb **streng** monoton in `wB`,
sobald `traceB(st,o) > 0` — das ist die Kopplung.

Daraus folgt in `Research.Model.Coupling`:

| Satz | Inhalt |
|---|---|
| `Research.Tam.drive_mono_wB` | `drive` ist monoton in `wB` |
| `Research.Tam.drive_strict_wB` | `drive` ist streng monoton in `wB`, sobald `traceB > 0` |
| `Research.Tam.delta_mono_wB` | der Lerndruck ist monoton in `wB` |
| `Research.Tam.updateA_mono`, `updateA_strict` | die Aktualisierung von `wA` ist monoton bzw. streng monoton in `wB` |
| `Research.Tam.milestone_update_coupled` | im TAM gilt `wA ≠ wA'` bei gleicher Spur, aber verschiedenem `wB` |
| `Research.Tam.locality_not_sufficient` | **`Locality` ist nicht hinreichend** für Kanalunabhängigkeit |

**Die Konsequenz für die funktionalen Ziele.** G3 (Assoziation) und G5
(kontinuierliches Lernen) verlangen, zwei Erfahrungen auseinanderhalten zu
können. Die formale Kanaltrennung (`A5`) leistet das nicht: die Kopplung
erfolgt über die postsynaptische Aktivität, nicht über den Reiz. Der
Sollzustand `ChannelIndependence` in `Research.Goals` ist die daraus
abgeleitete, stärkere Forderung. Sie ist im TAM **nicht** erfüllt — ein
negatives Ergebnis, das in [`../findings/F-11.md`](../findings/F-11.md)
festgehalten ist.

**Die Konsequenz für die Mechanikentwicklung.** Weil die Kopplung an der
postsynaptischen Aktivität hängt, ist der naheliegendste Weg zu
Kanalunabhängigkeit eine *strukturelle* Trennung (Kandidat M-9 in
[`../mechanisms/`](../mechanisms/)). Das macht die strukturelle Dynamik
(Kandidat M-7) zur Voraussetzung für G3 — die Stufen 04 und 05 der Leiter
sind damit nicht unabhängig bearbeitbar.

## Die Depressionsdynamik (`LR-0011`)

Die zweite quantifizierte Wechselwirkung ist die **Akkumulation des
Depressionsdrucks** über viele Lernereignisse hinweg. Sie ist in
`Research.Model.Horizon` formalisiert:

```text
traceA(n) = rho^n · peak       -- die Spur klingt ab
drive     > 0                  -- der Antrieb ist positiv
deltaA(n) = eta · drive · (traceA(n) − theta)
```

Solange `traceA(n) > theta` ist der Druck positiv (das Lernen hilft), sobald
`traceA(n) < theta` ist er negativ (das Lernen stört). Da `rho^n · peak → 0`
für `rho < 1`, gibt es zwangsläufig einen Schritt `n`, ab dem der Druck
negativ ist — und ab dann sinkt `wA` bei jedem weiteren B-Schritt bis auf
null. Formal:

* `Research.Tam.exists_n_trace_below` — die Spur unterschreitet `theta`.
* `Research.Tam.retention_horizon` — es gibt ein endliches `n` mit
  nichtpositivem Druck.
* `Research.Tam.abSeq_wA_zero` — danach ist `wA = 0`.
* `Research.Tam.tam_no_durable_retention_A` — **das TAM speichert A nicht
  dauerhaft.**

Diese Wechselwirkung ist zwischen *zeitlicher Dynamik* und *Verhaltensregel*
verortet: sie ist keine Eigenschaft einer einzelnen Regel, sondern des
Zusammenspiels von Spurenabfall (`rho`) und Depressionsschwelle (`theta`).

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

Die weiche Landung ohne Lerndruck lässt ein Gewicht unverändert
(`softUpdate_at_zero_nonpos` in `Research.Model.SoftLanding`). Im gemeinsamen
Pool ändert der Wettbewerb diese Aussage. Ein positiver Paarbeitrag an einer
Synapse kann die andere schwächen, obwohl sie selbst keinen Paarbeitrag erhält.
Die kombinierte Dynamik erhält die synaptischen Grenzen und die Intervalle
der lokalen Wartung über beliebig viele Zeitstapel. [LR-0015](../investigations/LR-0015.md)
