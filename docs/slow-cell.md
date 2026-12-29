# Die Reihenfolge zweier Reize im langsamen Zellzustand

Die vorhandene [kontinuierliche Zelle](https://github.com/SirGator/NERVA/blob/8818f9e/src/core/continuous.rs)
kann neben der sichtbaren Aktivität einen zweiten Zustand führen.
Mit Strom $z$, alter Aktivität $x$ und altem Zustand $s$ gelten

$$
l=\rho s+\beta z,\quad u=\sigma(rx+az+c),\quad
v=\tanh(mx+z+b+\gamma l),\quad y=(1-u)x+uv .
$$

Die Aktualisierung sieht den ursprünglichen Strom. Der neue
langsame Zustand geht in den Kandidaten ein. Die
[gemeinsame formale Definition](../src/NERVA/Dynamics/SlowCell.lean)
komponiert dazu die bestehende [Zellregel](cell-update.md) mit
einem veränderten Versatz. Für $|x|\le1$ bleibt $|y|\le1$. Für
$0\le\rho\le1$ und $\beta=1-\rho$ bewahrt $l$ außerdem eine
gemeinsame Betragsgrenze von altem Zustand und aktuellem Strom.

## Vertauschte Reihenfolge

Zwei Versuche beginnen im selben langsamen Zustand und liefern
zunächst die Ströme $A,B$ bzw. $B,A$. Nach $n$ weiteren identischen
Strömen ist die Differenz der langsamen Zustände genau

$$
\Delta l = \rho^n\beta(1-\rho)(B-A).
$$

Bei normiertem Eingangsgewinn und $n=2k$ ist der Betrag höchstens
$|B-A|/(k+1)^2$. Die Schranke gilt gleichzeitig für alle
$\rho\in[0,1]$. Ein hoher Wert erhält eine Änderung länger, verkleinert
aber den unmittelbaren Unterschied zwischen den zwei Reihenfolgen.

Im [direkten Tokenfall](../Token/Memory/SlowInput.lean) gilt für
einen über drei Schritte konstanten Strom dieselbe normierte Regel
mit $\rho^3$ je Ereignis. Nach 64 weiteren gleichen Tokenreizen ist
die Differenz dann höchstens $|B-A|/1089$. Das gilt für den einzelnen
langsamen Pfad einer Zelle mit diesen Eingangsströmen. Rückkopplung
kann nach identischen Tokens unterschiedliche Ströme erzeugen. Auch
Aktivitäten und Synapsen können die Reihenfolge noch unterscheiden.
Beim freien Training muss $\beta=1-\rho$ gesondert geprüft werden.

## Rückwärtsrechnung mit zwei Zuständen

Für Gradienten $d,e$ an den beiden Ausgängen $y,l$ setzen wir

$$
q=d u(1-v^2),\quad p=d(v-x)u(1-u),\quad w=e+q\gamma.
$$

Der [Satz `pullback`](../src/NERVA/Dynamics/SlowCell.lean) beweist
gemeinsam die Ableitungen nach allen elf Größen für reelle Zahlen
und differenzierbare Eingangspfade.

| Größe | Beitrag |
|---|---|
| frühere Aktivität $x$ | $d(1-u)+qm+pr$ |
| früherer langsamer Zustand $s$ | $w\rho$ |
| Strom $z$ | $q+pa+w\beta$ |
| $m,b$ | $qx,q$ |
| $r,a,c$ | $px,pz,p$ |
| $\rho,\beta,\gamma$ | $ws,wz,ql$ |

Die diskreten Entscheidungen zur Freisetzung synaptischer Spuren
und die Gleitkommafehler von CPU und GPU werden hier ausgeklammert.

~~~sh
lake build NERVA Token
lake env lean -DwarningAsError=true src/NERVA/Dynamics/SlowCell.lean
lake env lean -DwarningAsError=true Token/Memory/SlowInput.lean
~~~

Die [Schranke für Parameteränderungen](slow-drift.md) begrenzt den
Unterschied des langsamen Beitrags nach einem Lernschritt bei beliebig
langen gemeinsamen Stromfolgen.
