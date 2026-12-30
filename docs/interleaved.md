# Welche Zustände dürfen benachbarte Threads gemeinsam lesen?

Im [GPU-Versuch](https://github.com/SirGator/NERVA/blob/93cb80a/docs/research/cuda-activity.md)
stehen die kurzfristigen Spuren derselben Synapse in 32 unabhängigen
Beispielen nebeneinander im Speicher. Die Neuronen eines Beispiels
dürfen alle seine Kanten verwenden. Zum Nachweis der Unabhängigkeit
betrachten wir den Zustand einschließlich der Freigabezeitpunkte
und der für das nächste Update relevanten Vorgeschichte.

Für `B` Folgen und `E` Synapsen verwendet
[Interleaved.lean](../src/NERVA/Runtime/Interleaved.lean) den Index
`B * k + b` für Kante `k` und Folge `b`. Der Typ `Fin (E * B)`
schließt Überläufe der mathematischen Indexmenge aus.
`distinct` schließt Doppelbelegung aus. `sample_pack` und
`pack_sample` zeigen beide Richtungen des verlustfreien Umordnens.

`trajectory` gilt für jeden Anfangszustand einschließlich eines
zurückgeladenen Zwischenstands. Bei gleicher lokaler Übergangsfunktion
ergibt das Auslesen der Folge nach einem beliebig langen Präfix exakt
die unabhängige Rechnung. `independent` erlaubt es, Anfangszustand und
Eingaben aller anderen Folgen zu ändern. Vorausgesetzt ist, dass keine
anderen Folgen als Argument der lokalen Übergangsfunktion vorkommen.
Zu einem späteren Zeitpunkt zusammen aktualisierte Grundgewichte
können die Folgen wieder koppeln.

`group_gradient` zeigt die Gleichheit der geordneten Reduktion bei
gleicher Liste von Folgen, beliebigem Startwert und gleicher
Akkumulationsoperation. Damit ist auch eine nichtassoziative Summe
erfasst. Für die Rückwärtsrechnung gehören die benötigte Aufzeichnung
und die äußeren Ableitungen zu den Eingabedaten des Rückwärtsschritts.
Der Satz erlaubt keine Umordnung der Summanden.

## Potenzen von zwei und gemeinsame Berechnung einer Zeile

Für `B = 2^s` belegt `shifted_slot` drei Gleichungen. Der Index entsteht
durch Linksverschiebung von `k` um `s` Stellen und Addition von `b`.
Die Rechtsverschiebung liefert `k`, die bitweise Verknüpfung mit
`B - 1` liefert `b`. Das deckt die benutzten Breiten 8, 16, 32 und 64 ab.

Bei mehreren Threads pro Zeile entsteht ein weiterer möglicher
Rundungsunterschied. `gather_eq_foldl` vergleicht eine blockweise
Auswertung mit der seriellen Schleife. Jeder Block enthält höchstens
`width` gültige Produkte, die letzte Gruppe darf kürzer sein.
Bei `row.length ≤ width * rounds` stimmt das Ergebnis für jeden
Anfangswert und jede Akkumulationsfunktion überein. Dabei wird der
alte Akkumulator **innerhalb** jedes Blocks fortgeführt. Eine
vorgezogene Summe über den Block wäre eine andere Rechnung.

`cooperative_trajectory` verbindet diese Aussage mit der laufenden
Dynamik. Die benutzte Produktliste und die Anzahl der Blöcke dürfen
vom aktuellen Zustand und vom jeweiligen Reiz abhängen. Wird für
jeden solchen Zustand die gesamte Liste geordnet verarbeitet, ist
auch nach beliebig vielen Schritten der Folgezustand derselbe.
Das setzt gleiche Einzelprodukte und dieselbe Übergangsfunktion
voraus. Der Satz modelliert die mathematische Funktion eines solchen
Schritts, die CUDA-Synchronisation bleibt gesondert zu prüfen.

Der Beweis beschreibt das Datenlayout. Das Einhalten der Maschinen-
und Allokationsgrenzen, die Reihenfolge der GPU-Speicherzugriffe
und die Übereinstimmung der tatsächlich verwendeten Rechenoperationen
sind Eigenschaften der Implementierung. Dazu gibt es
[Bitvergleiche](https://github.com/SirGator/NERVA/blob/93cb80a/tests/cuda_activity.rs)
und [vollständige Trainingsvergleiche](https://github.com/SirGator/Nerva-Token/blob/c70a9d8/docs/benchmarks/dialog-interleave.md).

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Runtime/Interleaved.lean
lake build NERVA Token
~~~
