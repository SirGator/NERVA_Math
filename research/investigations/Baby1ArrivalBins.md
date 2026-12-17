# Baby-1 · Belegte Ankunftsfenster und relative Bewegungszählung

Ein beobachteter Spike steht in diesem Zählmodell für ein belegtes Paar
aus Empfänger und Zeitfenster. Mehrere verschiedene eingehende Ereignisse
am selben Empfänger im selben Fenster belegen dasselbe Paar. Andere
Empfänger dürfen dasselbe Zeitfenster benutzen. Die Annahme definiert
eine binäre Beobachtung und legt keine Membrandynamik, Schwelle oder
Refraktärzeit fest. Für einen Empfänger stimmt sie mit der Belegung
des vorhandenen binären NSCRD-Rasters überein.
[Lean-Modul](../lean/Research/Perception/ArrivalBins.lean)

## Formale Aussagen

Die Zahl beobachteter Spikes ist die Kardinalität des Bildes der
endlichen Ereignismenge unter der Zuordnung zu Ankunftsfenstern.
Sie ist höchstens so groß wie die Ereignismenge. Genau bei injektiver
Zuordnung auf dieser Menge stimmen beide Zahlen überein. Werden
Empfänger und Zeit zusammen betrachtet, muss dafür der Zeitplan nur
innerhalb jedes Empfängers injektiv sein.

Im simultanen Fall bleibt in einem gemeinsamen Zeitfenster genau die
Zahl belegter Empfänger erhalten. Bei einem Empfänger entspricht jede
nichtleere Ereignismenge einer einzigen Belegung. Ein leerer Eingang
bleibt leer. Bei einem Empfänger begrenzt die Fensterzahl die überhaupt
erreichbare Spikezahl.

Für positive Gesamtzählungen bezeichnen `f` und `s` die Zahlen der
schnellen und langsamen Ereignisse. Ihre schnelle Fraktion
`f/(f+s)` ist für Gruppe 1 genau dann kleiner als für Gruppe 2, wenn
`f₁·s₂ < f₂·s₁` gilt. Erhält der Relay pro Gruppe dieses
Kreuzproduktverhältnis zwischen Eingangs- und Ausgangszählung,
erhält sich die Reihenfolge. Das gilt auch bei unterschiedlich
starker gemeinsamer Skalierung pro Gruppe und bei `s = 0`.
Bei ausbleibender Aktivität in beiden Kanälen liefert die
Beobachtungsfunktion keinen Fraktionswert.
Auch die Versuchsauswertung verwendet Kreuzprodukte und erfasst einen
fehlenden Fraktionswert an einem der beiden Orte gesondert.

Im Gegenbeispiel tragen zwei getrennte Feldorte je einen schnellen und
einen langsamen Empfänger. Eingehende Zählungen von 3 und 1 am ersten
Ort beziehungsweise 1 und 3 am zweiten Ort ergeben bei getrennten
Fenstern die Fraktionen **3/4** und **1/4**. Werden jeweils die
Ankünfte desselben Empfängers zu einem einzigen Fenster
zusammengefasst, beobachtet man an beiden Orten je einen schnellen
und einen langsamen Spike. Beide Fraktionen sind **1/2**.
[Grenzfälle und Zahlenprüfung](../validation/CheckArrivalBins.lean)

## Beobachteter Relay in Blender unter Debian

| Physische Aufnahme | Ursprüngliches Feld | Gestaffelter Relay | Simultane Kontrolle |
| --- | ---: | ---: | ---: |
| Erste Parallaxereihe | 2/16 richtig | 16/16 richtig | 0/16 richtig, 16 Gleichstände |
| Neue Szenenfamilie | 12/24 richtig | 24/24 richtig | 0/24 richtig, 24 Gleichstände |

In der ersten Reihe erhielten beide Relayvarianten 7.096 erregende
Ankünfte. Die Staffelung führte zu 7.096 Feldspikes gegenüber 908
bei simultaner Ankunft. Die größte lokale Charge sank von 32
gleichzeitigen Ankünften auf eine. In der unabhängig aufgenommenen
Szenenfamilie waren es 5.136 Ankünfte mit 5.136 beziehungsweise 668
Feldspikes. Zell- und Kontaktbudgets waren innerhalb der gestaffelten
und simultanen Kontrollen jeweils identisch. Die nativen Replays
waren exakt reproduzierbar.

[Erste Aufnahme und native Messung](https://github.com/SirGator/NERVA_Modell/blob/7038320462ec093bb48b061aff99c3965d61b2b8/research/action_effect/active_blender/debian_viewport/parallax/README.md#weiterleitung-mit-zeitlich-gestaffelten-ankünften) · [Unabhängige Szenenfamilie](https://github.com/SirGator/NERVA_Modell/blob/9582bcec50d03d61f3c90ed09ab8fd58718e2c1a/research/action_effect/active_blender/debian_viewport/parallax/family_transfer/README.md#unver%C3%A4nderter-relay-auf-der-neuen-bildfamilie)

Die Bildpositionen der Flächen und das Vorzeichen der Kamerafahrt
liefen in die externe Auswertung ein. Der Staffelgraph und seine
Kontrolle hatten feste Verbindungen und lokale Laufzeiten. Die
Kardinalitätssätze erklären, wie das modellierte Zusammenfallen der
Beobachtungsfenster eine strenge Zählordnung in einen Gleichstand
verwandeln kann. Ob das Membranmodell bei konkreten Reizzeiten jedes
Fenster so abbildet, ist eine Messfrage. Der Befund betrifft die
Weiterleitung vorhandener Bewegungsinformation nach der Bildaufnahme.
Eine Vorhersage vor dem Folgeframe wurde in diesen Relay-Vergleichen
nicht ausgewertet.

## Prüfung

```bash
lake build Research.Perception.ArrivalBins
lake env lean -DwarningAsError=true research/validation/CheckArrivalBins.lean
```
