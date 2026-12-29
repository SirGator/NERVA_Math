# Warum eine richtige Wahl ein kleines Gewicht ergeben kann

Beim [Erkunden durch Anregung innerer Zellen](https://github.com/SirGator/NERVA_Modell/blob/70a3c3f/research/token_ports/refinement-explore.md)
bildet die bisherige lokale Regel in einer Bedingung 62 richtige
Kontakte. Keiner erreicht die Vergleichsstärke 0,25. Die
[Formalisierung](../src/NERVA/Development/Feedback.lean) trennt
die beiden Fragen, wie gut zwei Ereignisse zusammenpassen und mit
welcher Steigung ihre Aktivitäten zusammenhängen.

## Beliebige Folge von Messwerten

$x$ ist hier die Aktivität der potenziellen Quelle bei der
Rückmeldung, $y$ die vorangegangene Aktivität des Empfängers.
Bei Skalierung um $a,b$ geht der laufend berechnete zentrierte
Produktzähler $C$ in $abC$ über. Für die beiden Quadratsummen
gilt entsprechend $U' = a^2 U$ und $V' = b^2 V$. Die Sätze
`step` und `co_moment` verwenden genau die Aktualisierung aus
`ActivityFormation` in reeller Arithmetik.

Mit positiven Verstärkungen und zwei variierenden Signalen bleibt
der Quotient $C/\sqrt{UV}$ unverändert. Damit gilt die Invarianz
auch für eine aus der positiven Korrelation berechnete Stärke
eines bereits gewählten Kontakts. Die Wahl der Quelle selbst
erfolgt weiterhin mit einem regularisierten Kriterium. Ihre
Invarianz folgt daraus nicht. Bei fehlender Streuung definiert
der Versuch die neue Stärke als null.

## Idealisierte binäre Impulse

Treten die beiden Impulse mit Häufigkeiten $p,q$ auf und gemeinsam
mit Häufigkeit $t$, dann ist die Kovarianz $ab(t-pq)$. Sie ist
bei positiven Amplituden genau dann positiv, wenn $t>pq$.
Bei perfekter Übereinstimmung gilt $t=p=q$ und für $0<p<1$
ist die Korrelation eins.

Mit $v=p(1-p)$, Quellamplitude $a$, Empfängeramplitude $b$ und
Regularisierung $\varepsilon>0$ beträgt die unbeschnittene
Steigung

$$
\frac{abv}{a^2v+\varepsilon}.
$$

Der Satz `reaches` zeigt für ein positives Ziel $w$ höchstens
gleich der Gewichtsgrenze, dass die projizierte Stärke genau
dann mindestens $w$ ist, wenn

$$
b \ge wa + \frac{w\varepsilon}{av}.
$$

Daraus folgt für $b\le wa$ selbst bei perfekter Übereinstimmung
eine Stärke unter $w$. Der zweite Summand wächst bei seltenen
Ereignissen. Die Aussage gilt für die angenommenen binären
Messwerte. Simulierte Aktivitätsspitzen schwanken. Für deren
tatsächliche Qualität und die spätere Bildentscheidung sind
gesonderte Messungen erforderlich.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Development/Feedback.lean
lake build NERVA Token
~~~
