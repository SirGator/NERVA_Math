# Wann erzwingt die innere Verschaltung einen Rückweg?

Der [Versuchsplan zum neuronalen Gewebe][plan] hält für einige Vergleiche
die Ein- und Ausgangsgrade jeder Zelle fest. Unter einer zusätzlichen
Voraussetzung ist damit eine streng einseitige Folge mehrerer verbundener
Schichten ausgeschlossen. Die [Lean-Beweise][lean] gelten für jede
endliche Zellmenge und beliebige natürliche Kontaktzahlen.

## Was wird gezählt?

Sei U die gesamte untersuchte Region. Wir zählen nur Kontakte mit
beiden Endpunkten in U. Die Zelle u hat im Inneren o(u) ausgehende
und i(u) eingehende Kontakte. Die Differenz zwischen diesen Zahlen
kann sich ändern, wenn man auch Kontakte zur Umgebung zählt.
Für einen beliebigen Teil S von U gilt

~~~text
Kontakte von S nach U ohne S  −  Kontakte von U ohne S nach S
    = Summe über u in S von (o(u) − i(u)).
~~~

Jede Kante mit beiden Endpunkten in S tritt rechts einmal als Eingang
und einmal als Ausgang auf. Die Summanden heben sich auf. Der Satz
`boundary` schreibt diese Identität als Gleichheit zweier Summen, damit
bei natürlichen Zahlen keine negative Differenz verloren geht.

**Zwei verschiedene Anforderungen** sind für Vergleiche wichtig.

1. Bleiben beide Grade jeder Zelle beim Übergang von Konstruktion A zu
   B jeweils gleich, bleibt auch die Differenz der Kontaktzahlen an
   jeder Grenze erhalten (`matched`). Dies gilt selbst dann, wenn
   manche Zellen viele Ausgänge und nur wenige Eingänge haben.
2. Gilt zusätzlich für jede Zelle o(u) = i(u), so gleichen sich die
   beiden Richtungen an jeder Grenze aus (`balanced`). Das gilt auch
   bei verschiedenen Graden verschiedener Zellen. Bei zwölf inneren
   Eingängen und zwölf inneren Ausgängen pro Zelle erfüllen alle vier
   geplanten Vergleichsformen diese Voraussetzung.

## Jeder Kontakt liegt dann auf einem gerichteten Umlauf

Betrachte einen inneren Kontakt x → y und alle von y aus über innere
Kontakte erreichbaren Zellen einschließlich y selbst. Diese Menge ist
nach außen abgeschlossen. Gäbe es einen Kontakt nach draußen, wäre
auch dessen Ziel erreichbar. Nach `balanced` kann somit auch kein
Kontakt von außen hereinkommen. Da x → y existiert, muss x bereits
in der Menge liegen. Also gibt es einen gerichteten Weg von y zurück
nach x. Dies ist der Inhalt von `return_path`.

Dieser Weg kann lang sein. Zwischen einem bestimmten Zellenpaar können
alle direkten Kontakte in dieselbe Richtung weisen. Auch mehrere
vollständig getrennte Kreise im Netz erfüllen die Voraussetzungen.
Der Satz sagt nichts über Dauer, Gewicht, Schwelle oder die tatsächliche
Übertragung eines Signals. Im [Token-Vorversuch][path] ließ sich
ein vorhandener Weg erst durch eine Änderung der Aktivität nutzen.

## Konsequenzen für vier Bauformen

Sechs Felder haben je 20 Zellen. Der Eintrag Mᵢⱼ ist die Anzahl der
Quellen aus Feld j pro Ziel in Feld i. `examples` prüft für jede
Bauform alle Zeilen- und Spaltensummen sowie die Platzgrenze von 19
auf und 20 neben der Diagonalen. Der Satz `half_table` prüft die
folgenden Werte für die Teilung zwischen den Feldern 0–2 und 3–5.

| Bauform | Kontakte innerhalb der ersten Hälfte | Hinaus | Hinein |
|---|---:|---:|---:|
| Zwei Quellen aus jedem Feld | 360 | 360 | 360 |
| Sechs Schichten mit je vier Quellen von jedem direkten Nachbarn | 640 | 80 | 80 |
| Sechs Gruppen mit je drei Quellen aus dem Vorgänger | 660 | 60 | 60 |
| Drei Stufen mit je acht Quellen aus der vorigen Stufe | 360 | 360 | 360 |

Jede Hälfte besitzt 60 × 12 = 720 ausgehende Kontakte. In der
Schichtvariante verbinden nur die beiden mittleren Felder die Hälften.
Die Gruppenschaltung hat ihren Rückweg an einem anderen Ort. In der
dreistufigen Variante schneidet die Grenze die mittlere Stufe. Die
Verteilung der einzelnen Wege unterscheidet sich also auch bei gleicher
Zahl von Übergängen.

Für eine reine Vorwärtskette braucht mindestens eine Zelle mehr
ausgehende als eingehende innere Kontakte und mindestens eine weitere
das Gegenteil, sobald zwei aufeinanderfolgende Bereiche verbunden sind.
Man kann einen solchen Eingriff gegen eine Verdrahtung mit derselben
ungleichen Gradfolge prüfen. Ein Vergleich mit zwölf Ein- und Ausgängen
pro Zelle würde zugleich die Gradfolge verändern.

## Nachprüfen

~~~sh
lake build Token.Scaling.TissueBalance
lake build Token
~~~

[plan]: https://github.com/SirGator/NERVA/blob/98d91255d7aba8274cffbc1cd336126a9cbe0422/docs/tissue-research-goal.md
[path]: https://github.com/SirGator/Nerva-Token/blob/7514813471f878745f1de2c2e8e56c566e1501be/docs/benchmarks/hemispheres/README.md
[lean]: ../Token/Scaling/TissueBalance.lean
