# Wann erhält das Mitteln von E/I-Gewichten eine Entscheidung?

Das [Framework-Experiment](https://github.com/SirGator/NERVA/blob/e177f69/docs/research/local-consolidation.md)
kombiniert zu verschiedenen Zeitpunkten gelernte Beträge der Kontakte
eines Empfängers. Beim Prüfen eines bestimmten Reizes halten wir
die vorgeschalteten Zellen und ihre Zustände fest. Die vorzeichenbehaftete
Übertragung jeder Quelle sei sᵢ. Ein fehlender Kontakt hat Gewicht null.
Bei positiver Schwelle θ und erwarteter Entscheidung b = +1 oder −1
definieren wir den Abstand zur Schwelle vor der Gleichrichtung als

    M(w) = b (Σᵢ sᵢ wᵢ − θ).

Der [Lean-Beweis](../src/NERVA/Development/LocalConsolidation.lean)
verknüpft diesen Abstand mit der korrekten strikten Entscheidung
nach der Gleichrichtung. Der Zahlenwert eines negativen Stroms
ändert sich durch die Gleichrichtung. Die Seite einer positiven
Schwelle bleibt dabei erhalten.

## Gemeinsame Mittelung

Für den bisherigen Mittelwert u und einen neuen Stand v gilt bei
gemeinsamem Faktor η für erregende und hemmende Kontakte

    M(u + η(v − u)) = (1 − η) M(u) + η M(v).

Der Satz `preserved` überträgt jede gemeinsame Untergrenze der Abstände
auf beliebig viele aufeinanderfolgende Aktualisierungen mit einem
festen Faktor in [0,1]. Damit kann ein Raster bereits beherrschter
Entscheidungen erhalten bleiben. Die Voraussetzung gilt **für jeden
einzelnen Reiz**. Gute Durchschnittswerte reichen dafür nicht.

Bei η = 1/2 rettet die Mittelung eine falsche letzte Antwort genau
dann, wenn die vorherige Reserve den neuen Fehlbetrag übersteigt.
Gleichheit reicht bei strikten Entscheidungen nicht. Ein solcher
Gewinn ist ohne ausreichende Reserve unmöglich.

## Grenzen

Bereits zwei Kontakte mit Quellen +1 und −1 geben ein Gegenbeispiel
für die getrennte Mittelung. Sowohl (1, 0) als auch (4, 3) erzeugen
Strom eins und überschreiten die Schwelle 0,5. Ihr gemeinsamer
Mittelwert hält die Entscheidung. Mittelt man nur die Erregung
und lässt die Hemmung bei drei, fällt der Strom auf −0,5.

Die Rechnung gilt für reelle Beträge bei den jeweils gleichen
Quellströmen im Test. Frühere Gewichte müssen also bei denselben
abschließenden Rezeptoreinstellungen betrachtet werden. Änderungen
durch Rückkopplung, zwischenzeitliche Aktivitätsmessungen und
Rundung an der Schwelle benötigen eigene Prüfungen.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Development/LocalConsolidation.lean
lake build NERVA Token
~~~
