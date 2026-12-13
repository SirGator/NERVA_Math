# Die stärkste zusammenhängende Textstelle

[PassageMemory.lean](../lean/Research/Model/PassageMemory.lean)
untersucht die Entscheidung des Lesers in
`NERVA_Modell/research/examples/fast_memory/passage.rs`. Das
Rechengesetz gilt für beliebige reale Eingabefolgen, soweit sie
durch die hier verwendeten rationalen Modellgrößen beschrieben werden.

## Von allen möglichen Anfängen zu einem Zellzustand

Für jedes Wort j treffen vier vorab festgelegte Ströme ein. Sie heißen
a für den Anfang, b für den Abschluss, c für das Weiterführen
und h für den Zuschlag einer Einwortantwort. Ein Anfang i erhält
am eigenen Wort die Ladung aᵢ. Danach geht jede frühere Ladung v
bei Wort j in r v + cⱼ über. Wird sie abgeschlossen, kommt bⱼ hinzu.
Bei einer Einwortantwort beträgt der Wert aⱼ + bⱼ + hⱼ.

Die vollständige Vergleichsrechnung `enumerate` führt eine Liste
für jeden offenen Anfang und eine für alle bisherigen Abschlusswerte.
`candidate_counts` zeigt den Zuwachs um einen offenen Anfang und
um so viele abgeschlossene Kandidaten, wie jetzt Anfänge vorhanden sind.
Dagegen bewahrt `step` nur die höchste offene Ladung und den besten
bisherigen Abschluss. Weil die Fortsetzung bei r ≥ 0 monoton ist,
bleibt der stärkste alte Anfang ein stärkster unter den fortgesetzten
Anfängen. Erst danach kommt der Vergleich mit dem neuen Anfang hinzu.

`streaming_exact` beweist für jede nichtleere Eingabe, dass beide
Werte in der jeweiligen vollständigen Kandidatenliste vorkommen
und alle anderen Werte höchstens so groß sind. Eine Initialisierung
mit null wäre bei lauter negativen Werten fehlerhaft.
Bei mehreren maximalen Werten ist die Wahl einer bestimmten Position
kein Teil der Aussage.

## Konkurrenz und Grenzen

Die Funktion `TopTwo` zählt, gekappt bei zwei, wie viele Werte eine
beliebige monotone binäre Prüfung bestehen. `keep_two` zeigt, dass
man alle von mindestens zwei vorhandenen Kandidaten erreichten oder
übertroffenen restlichen Werte streichen darf. `two_step` behandelt
das anschließende gemeinsame Fortschreiben beider Listen. Damit gehen
auch zwei gleich starke Anfänge am selben Endwort in die Konkurrenz
ein. Die technische Umsetzung vergleicht bei Gleichstand zuerst
Ende und dann Anfang.

`negative_decay_reverses` widerlegt die Aussage für negative Faktoren.
`singleton_leak` zeigt, warum der einmalige Bonus einer Einwortantwort
beim Weiterführen zu verwerfen ist. `margin_preserves` gibt eine
bedingte hinreichende Schranke für den Erhalt der Rangfolge.
Es liefert selbst keine Schranke für numerische Rundungsfehler.

Die konkrete Simulation verwendet einen Wortabstand von 1 000 µs und
eine Membranzeitkonstante von 64 000 µs. Ihr Abklingen entspricht
näherungsweise exp(−1/64). Lean betrachtet einen gemeinsamen rationalen
Faktor und beweist weder das Gleitkommaverhalten der Implementierung
noch die Zuverlässigkeit der gelieferten Ströme. Der konstante
Speicherbedarf bezieht sich allein auf die Entscheidung über die
bereits vorliegenden Ströme. Vektorisierung, Textspeicher, Protokolle
und die vollständige Rechnung beim Training sind zusätzliche Kosten.
