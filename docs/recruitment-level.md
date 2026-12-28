# Wenn eine Zelle den Mittelwert nur teilweise ausgleichen kann

[Geprüftes Lean-Modul](../src/NERVA/Development/RecruitmentLevel.lean).
Die lokale Quelle habe Aktivität x mit Mittel m. Die gepaarte
Antwort abzüglich der freien Antwort sei r mit Mittel d. Die Quelle
ist erregend oder hemmend mit p gleich +1 oder −1. Ein möglicher
Kontakt hat Betrag w ≥ 0. Die Zelle könnte außerdem eine konstante
Korrektur b beitragen. Wir fragen, welchen Kontakt sie für diese
gemessenen Paare bevorzugen würde, wenn b etwas kostet.

## Herkunft der Auswahlregel

Wir minimieren im lokalen linearen Modell

    Mittel[(r − p w x − b)²] + ε w² + t b²

mit ε > 0 und t ≥ 0. Mit c = Cov(x,r) und v = Var(x) + ε entfällt
die konstante Var(r) beim Vergleich. Für gegebenes w minimiert
b = (d − p w m)/(1+t) den Fehler. Setze a = t/(1+t). Dann bleibt

    q w² − 2 p g w + a d²
    g = c + a m d
    q = v + a m²

Der Satz `eliminate` gibt den exakten Verlust bei einem anderen
b an. `bestLevel` zeigt seine Minimalität. Der Mittelwert einer
Folge aus mehreren Kontakten kann sich ebenfalls ändern. Darum muss
der Rest nach einer Auswahl neu bestimmt werden.

* a = 0 erlaubt vollständigen Ausgleich der konstanten Komponente.
  Die Regel hängt nur von Kovarianz und Varianz ab.
* a = 1 entspricht festem b = 0 und den rohen Produktmomenten.
  Kein endlicher Wert t erreicht diesen Grenzfall.
* Dazwischen reichen die vorhandenen laufenden Mittelwerte und der
  zentrierte Produktterm. `mixture` verbindet diese Größen mit der
  Summe der rohen Produkte auf jeder endlichen Beobachtungsliste.

Für p g > 0 ist p g / q das beste Gewicht vor einer Obergrenze.
Die Abnahme beim vollen Schritt ist das Quadrat der Punktzahl
p g / √q. Bei p g ≤ 0 kann kein zugelassener Betrag den Fehler
senken. Siehe `decrease` und `ineligible`. Diese Rechnung erklärt
die Rangfolge, sie schreibt die tatsächlichen Gewichte nicht vor.

## Wann wird Hemmung unwahrscheinlicher?

Für festes Fenster mit m d ≥ 0 und gleichbleibender nichtnegativer
Schwelle kann eine Steigerung von a keine zuvor abgewiesene
hemmende Quelle zulassen. Der Satz `inhibitory_subset` bezieht
sich auf die Zulassung vor dem Wettbewerb. Wenn die Zelle bereits
stärker antwortet als im gepaarten Fenster, kann d negativ sein.

Bei zwei Beobachtungen (x,r) = (0,9), (1,7) beträgt g bei a = 1/16
genau −1/4, bei 1/8 genau 0 und bei 1/4 genau +1/2. Das Beispiel
`two_samples` zeigt den Vorzeichenwechsel bei unveränderten Daten.

Nach dem Abzug δ u einer gewählten Quelle mit Aktivität u gilt
für die nächste Quelle x nach `next_evidence`

    g_neu = g − δ (Cov(x,u) + a m Mittel[u]).

Ändern sich die gewählten Quellen, ändern sich auch die folgenden
Fenster. Es ist daher keine monotone Anzahl hemmender Kontakte im
gesamten Graphen bewiesen. Ebenso sind weder Spike-Antworten noch
die Qualität der späteren Generierung durch die Rechnung garantiert.
