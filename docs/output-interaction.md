# Wie gut erklären paarweise Effekte die Ziffernwerte?

[Nachweis in Lean](../Token/Research/OutputInteraction.lean) ·
[Versuchsplan][plan] · [Messung in Token][messung] ·
[Wechsel des Bezugsnamens](reference-switch.md)

Für ein festes Namenspaar liegen acht Werte vor. Die Lernwelt `w`,
die Reihenfolge der beiden verschiedenen Kategorien `c` und der
gefragte Name `q` nehmen je zwei Werte an. Die Funktion `z(w,c,q)`
gibt die Differenz der Logits für 1 und 2 vor der ersten Ausgabe an.
Wir betrachten die acht Zahlen als reell. Ausgaberundung und
Messfehler des Programms gehören nicht zum Satz.

## Ein genauer Abstand

Wir erlauben drei beliebige Zahlentabellen mit je vier Einträgen.
Ist jede Wirkung aus zwei der drei Größen zusammensetzbar, gilt

~~~text
g(w,c,q) = a(w,c) + b(w,q) + d(c,q).
~~~

Darin stecken auch alle Konstanten und Einzeleffekte. Zum Beispiel
darf eine Lernwelt grundsätzlich die 1 bevorzugen. Auch eine
Vorliebe für den linken Namen, die von der Reihenfolge der
Kategorien abhängt, ist zulässig.

`score` multipliziert die acht Werte mit wechselnden Vorzeichen
und bildet ihren Mittelwert K. Die erste Lernwelt, die erste
Kategorienfolge und die Frage nach dem linken Namen erhalten je
das Vorzeichen +1, ihre Gegenstücke je −1. `zero_iff` zeigt, dass
genau die oben beschriebenen Tabellen K = 0 haben. Für sämtliche
anderen Tabellen beantwortet `sharp` die Frage nach dem kleinsten
möglichen maximalen Fehler.

~~~text
min  max    |z(w,c,q) − g(w,c,q)| = |K|
 g   w,c,q
~~~

Bei einem Fehler von höchstens ε je Feld ist der Betrag des
mittleren vorzeichenbehafteten Fehlers höchstens ε. Für jede
zulässige Näherung fällt ihr eigener Anteil an K heraus. Umgekehrt
zieht `fit` an jedem Feld genau K mal das zugehörige Vorzeichen ab.
Das Ergebnis hat K = 0 und an jedem Feld beträgt der Fehler |K|.

## Was aus einem Messwert folgt

Ein K von 0,47 Logitpunkten verlangt für diese acht Werte bei jeder
solchen Näherung mindestens 0,47 Punkte Fehler an mindestens einer
Stelle. Eine additive Verschiebung aller Werte lässt K unverändert.
Wechseln alle vier Differenzen zwischen den Welten in die richtige
Richtung und sind sie im Betrag größer als t ≥ 0, folgt K > t/2
aus `consistent`. Die [technische Probe][messung] enthält ein Beispiel
für ein positives K mit einem falschen Vorzeichen.

Die Aussage gilt je Namenspaar und Lernstand. Ein Mittel über Paare
kann gegenläufige Wirkungen verdecken. Eine Wechselwirkung auf den
Ausgängen beweist weder das Abrufen einer Regel noch eine bestimmte
innere Verschaltung. Auch eine auf die acht Fragen spezialisierte
Tabelle kann den gleichen Wert liefern. Darum werden daneben die
freien Antworten und der Transfer auf unbenutzte Namen geprüft.

~~~sh
lake build Token.Research.OutputInteraction
~~~

[plan]: https://github.com/SirGator/NERVA/blob/7ebd5c2f057e6d7df9a0ef130cb4947011e74bf3/docs/research/retention-output-protocol.md
[messung]: https://github.com/SirGator/Nerva-Token/blob/0a9222e37ace9b19b605ab3da695c1d90aa5d8d5/docs/benchmarks/recovery/output.md
