# Wann legen geübte Kombinationen eine neue Antwort fest?

[RuleCombinations.lean](../src/NERVA/Dynamics/RuleCombinations.lean) betrachtet eine Auswahl zwischen zwei Positionen. Das erste Merkmal kann etwa angeben, ob ein Verb die genannte Position auswählt oder weglässt, das zweite die im Satz genannte Position. Ein gemeinsames Umdrehen beider Merkmale ändert die Antwort nicht.

## Eine notwendige und hinreichende Bedingung

Nehmen wir an, die Wahl einer Position beruht auf zwei binären Merkmalen, je einem pro beteiligtem Wort. Für jeden Übungsfall verbinden wir die beiden Wörter durch eine Kante. Dieser Graph beschreibt die Übungen. Er sagt nichts über die Verschaltung im lernenden Netz aus.

`agrees_iff` zeigt, wann zwei solche Beschreibungen dieselben Übungsantworten liefern. In jeder zusammenhängenden Komponente dürfen sie alle Merkmale gemeinsam umkehren. Weitere Unterschiede sind ausgeschlossen.

`determined_iff` folgt daraus in beiden Richtungen. Die Antwort einer ungeübten Kombination ist innerhalb dieser Modellklasse genau dann eindeutig, wenn es einen ungerichteten Weg zwischen ihren Wörtern gibt. Liegen beide Wörter in getrennten Komponenten, lässt sich eine Komponente umkehren. Alle Übungsantworten bleiben gleich, die neue Antwort kehrt sich um. Es reicht also nicht aus, dass jedes Wort mindestens einmal vorkommt.

## Vier Verben und vier Positionswörter

Der [Versuch in NERVA Token](https://github.com/SirGator/Nerva-Token/blob/914049d/docs/benchmarks/dialog-words-rule-combinations-protocol.md) enthält in der Grundbedingung acht der 16 Kombinationen. `three_practiced_corners` prüft, dass jede fehlende Kombination die vierte Ecke eines Rechtecks mit drei geübten Kombinationen ist. `complete` beweist die Übereinstimmung in allen 16 Fällen, **sofern beide Antwortfunktionen in die zwei binären Merkmale zerfallen**.

Beispielsweise bilden `Nenne das erste`, `Überspringe das erste` und `Überspringe das hintere` die drei geübten Ecken für `Nenne das hintere`. Die Zuordnung an der fehlenden Ecke wird durch die drei übrigen Zuordnungen bestimmt. Eine reine Tabelle geübter Antworten muss diese Beziehung nicht fortsetzen.

## Was muss ein gemessener Ausgang zusätzlich erfüllen?

Halte das Paar möglicher Antworten in derselben Reihenfolge fest. Betrachte für jede Anweisung die Differenz der Ausgabewahrscheinlichkeiten für das erste und das zweite Element. Für die drei geübten Ecken heißen diese Werte x, y, z und für die fehlende Ecke t. Nach Ausrichtung an der korrekten Position sollen die ersten drei Abstände je mindestens m ≥ 0 betragen.

Wenn zusätzlich der Betrag von `t − xyz` höchstens δ ist, liefert `transfer_bound` für den vierten ausgerichteten Abstand die Untergrenze `m³ − δ`. Mit δ < m³ gewinnt der richtige Kandidat im Vergleich der beiden Wörter. Diese Zusatzannahme folgt aus keiner noch so guten Trainingswertung. Für die tatsächliche Ausgabe können zudem andere Tokens gewinnen. Der Beweis ist weder ein Lernverfahren noch ein Nachweis, dass NERVA eine solche Zerlegung erlernt.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/RuleCombinations.lean
lake build NERVA Token
~~~
