# Wie viel Austausch erzwingt die Aufteilung eines Kerns?

Der [Architekturversuch in NERVA][goal] vergleicht Kerne bei gleichem
Gesamtbudget. Für jedes Ziel sollen genau zwölf verschiedene innere
Quellen zur Verfügung stehen. Bei kleinen Hemisphären ist die Zahl
lokaler Quellen schon vor dem Lernen begrenzt.

## Eine Zielzelle

Sei P die Menge der eigenen Zellen, U die Menge aller zulässigen Quellen
einschließlich P und x eine Zelle aus P. Eine eingehende Verbindung
darf jede Quelle aus U außer x höchstens einmal benutzen.
[`feasible_iff`](../Token/Scaling/BridgeBudget.lean) beweist, wann es
eine Menge von genau d Quellen mit genau b äußeren Verbindungen gibt.

~~~text
0 ≤ b ≤ d
d − b ≤ |P| − 1
b ≤ |U ohne P|
~~~

Die zweite Grenze folgt daraus, dass x selbst entfällt. Für die
Umkehrung wählt man d−b verschiedene lokale Quellen ohne x sowie b
verschiedene äußere Quellen. Wegen der disjunkten Mengen sind alle d
Quellen verschieden. Zusätzliche Beschränkungen für die Zahl ausgehender
Kontakte, die Polaritäten oder die Erreichbarkeit können die Auswahl
weiter einschränken.

## Gesamter Kern

In einer Gruppe mit n Zellen braucht jedes Ziel mindestens
`max(0, d − (n − 1))` äußere Kontakte. Bei einer Partition ordnet das
Ziel jeden Kontakt genau einer Gruppe zu. Damit ist die Summe der lokalen
Untergrenzen eine Untergrenze für den ganzen Kern. Die Beweise
`necessary`, `part_bound` und `budget` bilden diese drei Schritte ab.

| Zahl der Gruppen | Größen bei 32 Zellen | Mindestens nötige Brücken von 384 | Zellen je Gruppe bei 240 |
|---:|---|---:|---:|
| 1 | 32 | 0 | 240 |
| 2 | 2 × 16 | 0 | 120 |
| 3 | 2 × 11 und 10 | 74 | 80 |
| 4 | 4 × 8 | 160 | 60 |
| 6 | 2 × 6 und 4 × 5 | 244 | 40 |
| 8 | 8 × 4 | 288 | 30 |
| 16 | 16 × 2 | 352 | 15 |

Die sieben Werte prüft `reference`. Bei 16 Gruppen im kleinen Kern hat
jede Zelle genau eine mögliche lokale Partnerin. Von zwölf Kontakten
müssen mindestens elf von außen kommen. Ein Vergleich bei einem Viertel
äußerer Eingänge wäre hier unmöglich.

Bei 240 Zellen teilen alle sieben Gruppenzahlen die Kernbreite ohne Rest.
Die kleinste Gruppe hat 15 Zellen. Für jede geteilte Variante prüft
`wider` die Platzbedingungen bei 0, 1, 3 und 6 äußeren Quellen pro Ziel.
Bereits eine gleich große Nachbargruppe stellt ausreichend viele
mögliche äußere Quellen. Dies ist eine Aussage über zulässige Graphen.
Wie viele Signale tatsächlich übertragen werden und wie gut Aufgaben
gelingen, muss der Versuch zeigen. Gemeinsame Ausgabeports können auch
beim Fehlen direkter Brücken indirekten Austausch erlauben.

Für den Fall **zusätzlich festgehaltener Ausgangsgrade** beschreibt
die [Richtungsbilanz](tissue-balance.md), welche Rückwege an einer
inneren Grenze erzwungen sind.

## Prüfung

~~~sh
lake build Token.Scaling.BridgeBudget
lake build Token
~~~

[goal]: https://github.com/SirGator/NERVA/blob/bd0293700a84936af9b4c10573db6abb11e69cce/docs/architecture-research-goal.md
