# Wann kehrt ein gemeinsames Lernfenster das Vorzeichen um?

[Lean-Modul](../src/NERVA/Development/Exposure.lean).
Die lokale Regel sieht je möglichem Kontakt zwei Zahlen. x ist das
Quellsignal. y ist die spätere gekoppelte Antwort abzüglich der freien
Antwort. Für eine Gruppe von Beobachtungen ist C die Summe der
zentrierten Produkte. Die Populationskovarianz lautet C geteilt durch
die Gruppengröße.

Wir betrachten zwei Gruppen A und B, etwa den ersten Satz aus Ruhe
und die folgenden Sätze bei laufender Aktivität. Für ihre Größen n
und m sei N = n + m. Die Differenzen der Gruppenmittel von x und y
heißen Δx und Δy. Dann gilt exakt für die im Framework verwendete
laufende Aktualisierung in reeller Arithmetik

$$
N C_{A+B} = N (C_A+C_B) + n m \, Δx \, Δy.
$$

Der Satz `pooled` folgt aus den tatsächlichen Momenten der
Aktualisierung. `permutation` erlaubt eine beliebige Umordnung schon
gemessener Paare. Das Vertauschen von Reizen vor der rekurrenten
Verarbeitung kann die später gemessenen Paare selbst verändern.

## Schwelle für eine hemmende Quelle

Es sei q die gepoolte Quellvarianz plus eine positive Regularisierung
und τ die minimale Punktzahl. Die Regel für die Zulassung vor dem
Vergleich mit weiteren Kandidaten lautet
$-C_{A+B}/(N\sqrt q) > τ$. Für N > 0 ist dies genau dann der Fall, wenn

$$
N (C_A+C_B) + τ N^2 \sqrt q < - n m \, Δx \, Δy.
$$

Bei nichtnegativen Einzelwerten C und nichtnegativer Schwelle setzt
das entgegengesetzte Verschiebungen der beiden Mittelwerte voraus.
Das sind die Aussagen `inhibitory` und `obstruction`. Die Regel wählt
Quellen mit vorgegebener Polarität. Kein Neuron ändert hier sein
Vorzeichen.

## Vier nachprüfbare Beobachtungen

| Gruppe | Paare (x, y) | C |
|---|---|---:|
| A | (0, 0.8), (0.2, 1) | 0,02 |
| B | (0.8, 0), (1, 0.2) | 0,02 |
| Zusammen | Alle vier Paare | −0,60 |

Die gemeinsame Kovarianz beträgt −0,15 und die Quellvarianz 0,17.
Bei einer Regularisierung von 0,0001 und einer Schwelle von 0,000001
ist der hemmende Kontakt in der gemeinsamen Gruppe zulässig.
`example_moments` und `example_inhibition` prüfen das konkrete Beispiel.
Der [Rust-Test](https://github.com/SirGator/NERVA/blob/main/src/development/local_pairing.rs)
verwendet dieselben Werte. Die numerische Übereinstimmung an diesen
Punkten liefert keine allgemeine Rundungsfehlerschranke.

Die [Übertragung von Kontakten](https://github.com/SirGator/Nerva-Token/blob/466e1fa/docs/benchmarks/direct-local-imprint.md)
zeigt, dass die Trainingsgeschichte die Quellwahl verändert. Wie
häufig eine Umkehr wie im Beispiel dabei konkret auftritt, bleibt eine
getrennte empirische Frage. Das Kriterium sagt weder den Sieg über
andere Kandidaten noch die spätere Leistung des Graphen voraus.

~~~sh
lake build NERVA Token
lake env lean -DwarningAsError=true src/NERVA/Development/Exposure.lean
~~~
