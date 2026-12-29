# Warum eine verzögerte lokale Antwort eine kleinere Rate erfordern kann

Der [Versuch zum Zeitpunkt der Korrektur](https://github.com/SirGator/NERVA/blob/bfbf490/docs/research/local-timing-protocol.md)
ändert die lokale Schrittweite nach 16 Aktualisierungen sowie die
Zeitlage der Antwortschätzung. [LocalTiming.lean](../src/NERVA/Development/LocalTiming.lean)
isoliert einen Fall, in dem die Zeitlage den Stabilitätsbereich
rechnerisch verändert.

## Ein konstanter Reiz und ein aktiver Empfänger

Vorausgesetzt sind feste Kontakte, konstante erregende und hemmende
Zuflüsse $s_i$ einschließlich Vorzeichen, ein linearer Empfänger
auf dem aktiven Ast und keine Begrenzung der Gewichte im betrachteten
Schritt. Für konstante Vergleichssignale bleiben nur die Mittelwerte
der Antwort. Jede Beobachtung im Fenster habe dieselbe Ausgangslage.
Bei Zielwert $\rho$, Restfehler $x=\sum_i s_iw_i-\rho$ und
beobachtetem Fehler $z$ ergibt die lokale Korrektur

$$
w'_i=w_i-\eta\frac{s_i z}{s_i^2+\varepsilon},
\qquad x'=x-kz,\qquad
k=\eta\sum_i\frac{s_i^2}{s_i^2+\varepsilon}.
$$

Der Satz `one_step` leitet die skalare Gleichung aus der gemeinsamen
Änderung aller Kontakte her. Die Größen beider Vorzeichen gehen
quadratisch in $k$ ein. Für $\varepsilon>0$ und $\eta\ge0$ gilt
$0\le k\le n\eta$ bei $n$ Kontakten.

## Die Zeitlage verändert die Grenze

Bei der aktuellen Antwort $z=x$ gilt
$x^2-(x')^2=k(2-k)x^2$. Jeder von null verschiedene Fehler
schrumpft betragsmäßig genau für $0<k<2$.

Bei der vorigen Antwort $z=y$ ist das Paar nach dem Schritt
$(x-ky,x)$. Für $k>0$ ist

$$
V(x,y)=2x^2+2k(x-y)^2+k^2(1+k)y^2
$$

positiv außerhalb des Ursprungs. Die Identität `lagged` ergibt

$$
V(x,y)-V(x-ky,x)=k(1-k)(2+k)(x^2+y^2).
$$

Für $0<k<1$ folgt ein gemeinsamer Kontraktionsfaktor kleiner
als eins für diese Energie. Bei $k=1$ bleibt sie erhalten, bei
$k>1$ wächst sie für jedes von null verschiedene Paar.
Das ist eine Aussage über beide aufeinanderfolgenden Fehler.
Der einzelne aktuelle Fehler kann trotz sinkender Energie wachsen.

Mit 16 Kontakten und $\eta=0{,}05$ gilt $k\le0{,}8$. Bei
$\eta=0{,}1$, $\varepsilon=0{,}01$ und 16 Einheitszuflüssen
liegt $k$ zwischen 1 und 2. Die Unterscheidung ist damit schon
in einem einzigen aktiven Modus relevant. Bei wechselnden Reizen
und neuen Kontakten, nicht konstanten Vergleichssignalen,
Gewichtsgrenzen oder Wechsel des Aktivierungsasts gilt der Beweis
nicht für den gesamten Graphen. Er liefert eine mögliche Erklärung
für Instabilität, keinen Nachweis der Ursache eines konkreten
Fehlversuchs.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Development/LocalTiming.lean
lake build NERVA Token
~~~
