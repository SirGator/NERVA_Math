# Bildinformation in einem binären Aktivitätsmerkmal

Für $m>0$ Bildpaare mit je einer Probe der Klassen A und B beginnen
beide Proben eines Paars im gleichen Netzzustand. Zwischen Paaren darf
der Zustand wechseln. Eine feste Ausleseregel pro Hemisphäre übersetzt
die Spikezahl oder den Vektor der Spikezahlen im Zeitfenster in ein
Bit. Die Regel vorab festlegen oder auf getrennten Daten kalibrieren.
Jedes Bild und jeder stille Versuch bleiben im Nenner.

Sind $a,b,c$ die Häufigkeiten der Antworten 10, 01 und 11 in der
Reihenfolge A, B, dann gilt für die Klasse $X$ und das Aktivitätsbit $Y$
$p=P(Y=1\mid X=A)=(a+c)/m$ und $q=P(Y=1\mid X=B)=(b+c)/m$. Für die
binäre Entropie $h$ mit natürlichen Logarithmen beweist
[Lean](CheckSensoryInformation.lean) einschließlich der Randwerte
$p,q\in\{0,1\}$

$$
\frac{(a-b)^2}{2m^2\ln 2}
\le I(X;Y)=
\frac{h((p+q)/2)-(h(p)+h(q))/2}{\ln 2}
\le 1 \quad \text{Bit}.
$$

Die untere Schranke folgt aus der Konkavität von $h(x)+2x^2$ auf
$[0,1]$. Genau bei $a=b$ sind Klasse und Bit in dieser Tabelle
unabhängig. Auch dann können alle Paare verschiedene Antworten
enthalten, wenn sich beide Richtungen aufheben.

**Rechenbeispiel.** Bei acht Paaren mit fünfmal 10, einmal 01,
einmal 11 und einmal 00 ergeben sich $p=0{,}75$, $q=0{,}25$ und
0,18872 Bit. Die Untergrenze beträgt 0,18034 Bit. Gleicht eine
Blockade die beiden Raten bei denselben Bildern an, müssen mindestens
vier der 16 Einzelantworten wechseln (`intervention`).

**Grenzen.** Wird nur ein Paar geprüft, liefern verschiedene Antworten
darauf bereits ein volles empirisches Bit. Ein Nachweis für neue
Bilder erfordert weitere Prüfungen. Zwei Hemisphären können dieselbe
Antwort kopieren. Ihre Einzelwerte sind dann redundant.
Getrennt nach Netzzustand auswerten.
Bei umgekehrter Zuordnung in zwei gleich häufigen Zuständen können
jeweils ein Bit und nach Zusammenfassung null Bit vorliegen
(`opposite_states`). Die Rechnung belegt keine kausale Nutzung
des Merkmals durch die Motorik.

```bash
lake env lean -DwarningAsError=true research/validation/CheckSensoryInformation.lean
```
