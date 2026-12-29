# Die Wirkung eines Updates auf den langsamen Zellzustand begrenzen

Wie stark kann ein Optimierungsschritt die Berechnung verändern?
Das hängt bei der [langsamen Zelle](slow-cell.md) auch davon ab,
wie nah ihre Retention bereits an eins liegt. Das
[Lean-Modul](../src/NERVA/Dynamics/SlowDrift.lean) betrachtet den
Beitrag zum Aktivierungskandidaten vor der Nichtlinearität.

## Vom Parameter zum Strom

Bei Ruhestart erfüllt $u=\gamma s$ für jeden Strom $z$ die Rekursion

$$
u^+=\rho u+g z,\qquad g=\beta\gamma .
$$

`effective` beweist die Gleichung für beliebige Stromfolgen und
entsprechend skalierten Anfangszustand. Zwei Zerlegungen mit gleichem
Produkt liefern denselben Beitrag in reeller Arithmetik. Die
Gradienten nach den Einzelfaktoren können sich trotzdem unterscheiden.

## Zwei Sätze von Parametern

Die ursprüngliche Zelle verwendet $\rho,g$, die veränderte
$\sigma,h$. Es gelte $0\le \rho,\sigma<1$. Beide beginnen in Ruhe
und empfangen zu jedem Zeitpunkt **denselben** Strom mit $|z|\le B$.
Dann gilt für beliebige endliche Länge

$$
|u|\le VB,\quad
|\tilde u-u|\le DB,\qquad
V=\frac{|g|}{1-\rho},\quad
D=\frac{|\sigma-\rho|V+|h-g|}{1-\sigma}.
$$

Der Beweis zerlegt die Differenz im nächsten Schritt als

$$
\tilde u^+-u^+
=\sigma(\tilde u-u)+(\sigma-\rho)u+(h-g)z .
$$

`path` erhält beide Schranken induktiv. `clipped` liefert die Form
für eine Implementierung, die ein Update nur bei $D$ unterhalb einer
festen Grenze akzeptiert. `stationary` beweist bei identischer
Retention und konstantem Strom die exakte Differenz der stationären
Beiträge $|h-g||z|/(1-\rho)$.

## Bezug zur Messung

Beim [positiven Start in der Jahresaufgabe](https://github.com/SirGator/Nerva-Token/blob/1b2133f/docs/benchmarks/dialog-year-slow.md)
sinkt die Retention zwischen Epoche 45 und 48 von 0,95730 auf 0,91429.
Bei konstantem Einheitsstrom verändert sich der stationäre Beitrag
von etwa −0,825 auf −0,333. Für diese beiden Messpunkte ergibt sich
$D\approx0{,}492$. Das ist die Differenz zwischen zwei Modellständen
über 330 Updates. Sie belegt für sich keine einzelne große Änderung.

Die Schranke gilt für den isolierten Beitrag und gemeinsame Stromfolgen.
Rückkopplung, andere synaptische Gewichte und diskrete Schreibereignisse
können die Ströme auseinanderlaufen lassen. Es gibt daraus keine
Garantie für eine Obergrenze des Sprachverlusts. Die Beweise betreffen
reelle Zahlen. Rundungsfehler der Laufzeit sind gesondert zu prüfen.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/SlowDrift.lean
lake build NERVA Token
~~~
