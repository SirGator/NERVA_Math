# Gemeinsame Wortgrenzen und die Grenzen des Kopierens

[Lean-Modul](../lean/Research/Model/SegmentMemory.lean) ·
[Nachrechnung](../validation/ReplaySegmentMemory.lean) ·
KM-735 bis KM-759 · [Kontaktänderungen](PathUpdate.md)

Im Schwesterprojekt `NERVA_Modell/research/segment_memory` untersucht
ein Leser den Anfang, ein anderer das Ende markierter Wortbereiche.
Beide Bewertungen sollen sich auf dieselbe Zerlegung beziehen.

## Was bedeutet die Umkehr?

Ein halboffenes Intervall [a,b) im Satz der Länge n wird rückwärts
zu [n−b,n−a). Länge und Einschließung bleiben erhalten. Die Reihenfolge
disjunkter Intervalle kehrt sich um. Ein markiertes Wort besitzt eine
Rollenart und je ein Bit für die Fortsetzung nach links und rechts.
Die Vorwärtsmarkierung allein trennt einen einwortigen Wert nicht lokal
vom Beginn einer längeren Angabe. Beide Richtungen zusammen bestimmen
den Zustand eindeutig.

Zwischen benachbarten Wörtern muss auf beiden Seiten dieselbe
Rolle offen sein oder auf beiden Seiten keine. Auch unmittelbar
aufeinanderfolgende Einzelwerte derselben Rolle sind so darstellbar.
`fits_reverse` charakterisiert, wie sich eine gültige Folge bei
Umkehr der Laufrichtung mit vertauschten Randzuständen verhält.

## Gemeinsames Optimum

Zwei Leser liefern vollständigen Zerlegungen die Werte u und v.
Die Kombination verwendet (1−w)·u + w·v. Für 0 ≤ w ≤ 1 bleibt jeder
gemeinsame Maximierer ein Maximierer. Bei Gleichstand ist die Auswahl
eines bestimmten Vertreters eine zusätzliche Regel. Ist eine Zerlegung
bei zwei Mischungen maximal, ist sie es auch überall dazwischen.
Das Beispiel in `new_solution` zeigt drei mögliche Zerlegungen.

| Vorschlag | Vorwärts | Rückwärts | Mittel |
| --- | ---: | ---: | ---: |
| A | 4 | 0 | 2 |
| B | 0 | 4 | 2 |
| C | 3 | 3 | 3 |

Die beste Kombination fehlt in einer Liste, die nur die beiden
Einzelsieger enthält. `exact_value` beweist für endliche, fortsetzbare
Schichten mit rationalen Gewichten, dass die rekursive Suche genau
den höchsten erreichbaren Pfadwert liefert. Die Schichten lassen nur
erlaubte Fortsetzungen zu. Die letzte Schicht muss einen geschlossenen
Zustand erzwingen. Der Satz verifiziert dieses abstrakte Schema.
Der Python-Code maximiert in der entgegengesetzten Laufrichtung mit
Fließkommazahlen und wird separat gegen vollständige Suche geprüft.

## Wann kann ein Leser den Wert überhaupt ausgeben?

`Pieces k value source` verlangt k nichtleere zusammenhängende,
disjunkte Stücke in der Reihenfolge des Texts. Die Wörter in den
Lücken werden ausgelassen. Bei k = 1 muss der Wert zusammenhängend
vorkommen. Bei freier Stückzahl ist die Teilfolgeneigenschaft notwendig
und hinreichend. Der konstruktive Rückweg nimmt ein Stück je Wort.
Zum Beispiel kann [1,3] aus [1,2,3] mit zwei Stücken gebildet werden.
[3,1] ist unmöglich. Durch `nested_copy` bleibt die Bedingung für
Werte erhalten, die aus einem zuvor kopierten Bereich entstehen.

Die Nachrechnung prüft alle 3 549 deutschen MTOP-Testanfragen ab
den extrahierten Wortidentitäten. Jede Zeile verwendet ein eigenes
Alphabet. Bei 3 429 Anfragen kommt jedes Blatt zusammenhängend vor,
bei 3 519 als Teilfolge. Die übrigen 30 können so nicht vollständig
richtig werden. Die zugehörigen beobachteten Trefferzahlen sind
2 440 und 2 468. Ein verändertes Grenzbit und ein als Treffer
ausgegebener unmöglicher Wert werden abgewiesen.

Beide Obergrenzen lassen jede Eingabe für jedes Blatt erneut zu.
Sie enthalten keine Bedingungen für die gemeinsame Belegung durch
Geschwister, für die Absicht oder die Genauigkeit des Lesers.
Die vollständige Zuordnung von Rohtext zu Symbolen und die Richtigkeit
der Markierungen werden in Lean nicht voraussetzungslos bewiesen.
