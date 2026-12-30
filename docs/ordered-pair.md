# Welche Eingabestelle entscheidet über die Ausgabe?

Eine Ausgabe kann stark auf den Inhalt einer Folge reagieren und
gleichzeitig ihre Reihenfolge verlieren. Um das zu prüfen, genügen
vier kontrollierte Fortsetzungen desselben Anfangs. An zwei
Positionen stehen `AA`, `BB`, `AB` und `BA`. Bis zum Messpunkt folgt
jeweils dieselbe Eingabefolge. Die Ausgabe soll bei `AB` das erste
Zeichen A und bei `BA` das erste Zeichen B bevorzugen.

Im [Lean-Modul](../Token/Stability/OrderedPair.lean) bezeichnet
`L` überall den Wert von Ausgabeneuron A abzüglich des Wertes von B,
auch wenn gerade B verlangt wird. Die mittlere Wirkung der ersten
Stelle heißt `F`, die der zweiten `S`.

\[
F=\frac{L_{AA}+L_{AB}-L_{BA}-L_{BB}}2,\qquad
S=\frac{L_{AA}+L_{BA}-L_{AB}-L_{BB}}2.
\]

Die Ausgabewerte können aus einem beliebigen nichtlinearen Netz
stammen. Für die Gleichungen sind weder unabhängige Eingaben noch
linear additive synaptische Wirkungen nötig.

## Inhalt und Reihenfolge

* `Gaps.repeated` zeigt \(F+S=L_{AA}-L_{BB}\).
* `Gaps.exchanged` zeigt \(F-S=L_{AB}-L_{BA}\).
* `Gaps.repetition_alone` liefert zu jeder Größe des ersten Effekts
  ein Beispiel, bei dem der zweite Effekt genau null ist.

`Gaps.margins` charakterisiert den nötigen Abstand. In beiden
Reihenfolgen gewinnt das verlangte Neuron gegen den jeweiligen
Tauschpartner mit mehr als \(\delta\) Punkten genau dann, wenn

\[
F-S > 2\delta + |L_{AB}+L_{BA}|.
\]

Der zweite Term erfasst eine einseitige Präferenz. Selbst bei
beliebiger gemeinsamer Verschiebung dieser Präferenz ist ein strikter
Vorsprung \(\delta\) auf beiden Seiten nur für \(F-S>2\delta\)
möglich. `Gaps.shared_preference` beweist auch die Umkehrung für die
beiden Kandidaten. Der Satz dient als Grenze, eine nachträgliche
Verschiebung ist kein Bestandteil der neuronalen Ausgabe.

## Alle Ausgabeneuronen

`order_contrast` identifiziert \(F-S\) mit dem bereits bewiesenen
[Kontrast zweier Verläufe](../Token/Stability/ContextPair.lean).
`both_unique` verlangt zusätzlich, dass in beiden Verläufen jedes
weitere Ausgabeneuron hinter dem jeweiligen Ziel zurückbleibt.
Für \(F\leq S\) und positive Temperatur begrenzt `confidence` das
Produkt der beiden korrekten Softmax-Wahrscheinlichkeiten durch
\(1/4\). Die Behauptung gilt für das Produkt zweier Entscheidungen
am betrachteten Messpunkt. Weitere Schritte einer frei erzeugten
Antwort sind darin nicht enthalten.

Die Aussagen gelten für reelle Werte. Der
[deutsche Eingriff](https://github.com/SirGator/Nerva-Token/blob/798a9e5/docs/benchmarks/dialog-assistant-year-order-protocol.md)
verwendet endliche Genauigkeit und einen eigenen Schwellenwert.
Ob zwei Verläufe sich an anderen Neuronen unterscheiden, folgt
aus der Messung an diesen beiden Neuronen allein nicht.

~~~sh
lake build Token.Stability.OrderedPair Token
lake env lean -DwarningAsError=true Token/Stability/OrderedPair.lean
~~~
