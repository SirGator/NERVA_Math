# Welche Grenzen bleiben bei schwankenden Reizen?

Im [Framework-Versuch](https://github.com/SirGator/NERVA/blob/7da040d/docs/research/local-background-protocol.md)
schwanken die Reizstärken auch innerhalb des Lernfensters.
Hintergrundreize sind positiv. Zwei Teile der Analyse lassen sich
voneinander trennen.

## Lokale Anpassung des Eingangs

Eine aktive Beobachtung überträgt $x_i$ durch eine erregende
Synapse mit Gewicht $w$. Die [relative Korrektur](local-recovery.md)
hat für $w x_i\geq 0$ die Form $C(w x_i)=c_i(4-w x_i)$ mit
$1/8\leq c_i\leq3/8$. Die Paarungsregel mit Regularisierung
$\delta=n\varepsilon$ lautet

$$w'=w+\frac{\sum_i x_i C(w x_i)}{\sum_i x_i^2 + \delta}.$$

Die [Schranke für das gesamte Fenster](../src/NERVA/Development/VariableRelease.lean)
verlangt $w\geq0$, $x_i\geq0$ und $\delta>0$. Für alle $x_i>0$
liege das zugehörige Gleichgewicht $4/x_i$ in einem Intervall
$[a,b]$. Bei $S=\sum_i x_i^2$ und $r=S/(S+\delta)$ wird der
Abstand von $w$ zum Intervall mit höchstens $1-r/8$ multipliziert.
Ein Gewicht im Intervall bleibt darin. Exakte Nullen tragen keine
Energie bei. Kleine positive Hintergrundwerte können das Intervall
stark verbreitern. Die Folgerung betrifft das Gewicht vor einer
eventuellen Projektion auf die zulässigen Grenzen.

## Trennung von Reiz und Hintergrund

Die [zweite Rechnung](../src/NERVA/Development/LocalSeparation.lean)
setzt die **tatsächlich erreichten** Zellaktivitäten voraus.
Bei $u\in[0,0{,}5]$ liegt die normierte Abgabe $F(u)/2$ zwischen
null und 0,25. Bei $u\in[2{,}8,5{,}2]$ liegt sie
[zwischen 0,9 und eins](drive-range.md). Liegen alle Werte des
letzten 64er-Fensters in den jeweiligen Bereichen und waren 18
bis 55 Reize anwesend, trennt der Mittelwert des Fensters alle
folgenden Werte innerhalb dieser Bereiche korrekt. Das ist
hinreichend und kann bei sehr unausgeglichenen Häufigkeiten
zu vorsichtig sein.

Bei den Rohwerten kann bereits ein Anteil von drei Vierteln
aktiver Reize mit Stärke $d$ und einem Viertel Hintergrund mit
Stärke $0{,}01d$ einen aktiven Reiz mit Stärke $0{,}7d$ unter
den Mittelwert drücken. Der Mittelpunkt aus je einem niedrigen
und hohen Messwert läge bei den vorgegebenen Rohwertbereichen
$[0{,}01d,0{,}08d]$ und $[0{,}7d,1{,}3d]$ immer dazwischen.
Das gilt auch für den Mittelpunkt der beiden normierten
Abgabebereiche. Die sichere Auswahl je eines Werts aus beiden
Bereichen ohne außen vorgegebene Kennzeichnung ist eine
zusätzliche Anforderung.

Die erste Schranke garantiert die Voraussetzungen der zweiten
bei allgemeinem Hintergrund nicht. Keine der beiden Rechnungen
legt die Antwort der nachgeschalteten E/I-Schaltung fest.

[Zeitlich begrenzte Lernspuren](local-eligibility.md) bestimmen die
Verteilung der gepaarten Reize bei längeren Vergleichsfenstern.
