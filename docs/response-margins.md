# Welche Fehlentscheidung bleibt bei gemeinsamem Lernen sichtbar?

In zwei Antworten stehen sich die Neuronen A und B mit umgekehrten
Zielen gegenüber. Es sei $x$ der Vorsprung von A in der ersten
Antwort, $y$ der Vorsprung von B in der zweiten. Die Zahlen enthalten
bereits die Skalierung durch die gemeinsame Vergleichstemperatur.

Die [bisherige Bedingung](../Token/Stability/ContextPair.lean) für
zwei Siege umfasst $x+y>|x-y|$ und den Sieg gegen alle weiteren
Kandidaten. Der [Zusatzverlust](../Token/Stability/ResponseMargins.lean)
kann den ersten Teil dieser Bedingung gezielter berücksichtigen.

Mit $p(t)=\log(1+\exp(-t))$ und $s(t)=1/(1+\exp(t))$ vergleichen wir

| Zusatzterm | Wert | Ableitungen nach $x$ und $y$ |
| --- | --- | --- |
| Gemeinsame Zuordnung | $p(x+y)$ | $-s(x+y),-s(x+y)$ |
| Getrennte Vorsprünge | $(p(2x)+p(2y))/2$ | $-s(2x),-s(2y)$ |

Die Herleitung ist in Lean mit reellen Zahlen überprüft. Bei
$x=y$ stimmen Wert und beide Ableitungen exakt überein. Bei
unterschiedlichen Vorsprüngen ist der zweite Verlust streng größer.
Das folgt aus der Identität

$$
(1+e^{-2x})(1+e^{-2y})
= (1+e^{-x-y})^2 + (e^{-x}-e^{-y})^2 .
$$

Die erste Variante lässt eine Verschiebung von $x$ um $b$ und von
$y$ um $-b$ unbemerkt. Die zweite weist der schwächeren Entscheidung
die betragsmäßig größere Ableitung zu. Bei $y\le 0$ und
$x+y\ge\log(99)$ erhält diese zweite Entscheidung damit einen Betrag
von mindestens $1/2$ gegenüber höchstens $1/100$ im Summenvergleich.

## Verbindung zum direkten Graphen

Erst an den Logits werden diese Beträge noch mit dem Gewicht des Terms
multipliziert und durch die Vergleichstemperatur geteilt. Die
Normierung erfolgt zusammen mit dem gewöhnlichen Sprachverlust.
Beide Zusatzterme betreffen nur die zwei jeweils betrachteten Neuronen.
Andere Konkurrenten gehören zum Sprachverlust. Gleiche Ziele erzeugen
keinen Zusatzterm. Bei der freien Generierung wird kein Gegenbeispiel
benötigt.

Die Schranke ist eine Aussage am Ausgabepunkt. Sie garantiert weder
einen bestimmten Gradienten an einer früheren Synapse noch eine
Verbesserung nach einem Optimiererschritt. Zur Beurteilung braucht
es beide vollständig frei erzeugten Antworten einschließlich Stopp,
Kontrollen mit gleichem Gewicht und Ergebnisse auf neuen Inhalten.

## Wann spielt der Vergleichspartner eine Rolle?

Im [Versuch zur späten Wortwahl](https://github.com/SirGator/Nerva-Token/blob/5d88ccc/docs/benchmarks/dialog-words-serial-roles-protocol.md)
haben vier Zeilen die Zielwörter A, B, B, A. Eine Paarung
vergleicht Zeilen 0/1 und 2/3, die andere 0/2 und 1/3. Jede
Zeile behält denselben richtigen und falschen Buchstaben.
Auch der Antwortanfang dieser Zeile bleibt gleich. Bei identischen
Buchstaben entfällt die Stelle in beiden Paarungen.

`separate_partners` beweist die Gleichheit der beiden getrennten
Zielfunktionen als Funktionen aller Parameter. Jede einzelne
Zeile trägt dieselbe Hälfte ihrer eigenen Strafe bei. Wo die
Gradienten existieren, stimmen sie dadurch ebenfalls überein.
Für die gemeinsame Strafe liefert `partner_factor` mit
\(J(x,y)=\log(1+\exp(-(x+y)))\) dagegen

\[
 e^{J(x,y)+J(z,w)}-e^{J(x,z)+J(y,w)}
 =(e^{-x}-e^{-w})(e^{-y}-e^{-z}).
\]

Die beiden Summen am Messpunkt sind nach `same_joint_partners`
genau dann gleich, wenn \(x=w\) oder \(y=z\). Das ist eine
punktweise Gleichheit und erzwingt keine identischen Gradienten.
Die Aussagen setzen identische Gewichte und Temperaturen voraus.
Sie treffen keine Aussage über Rundung in der Implementierung.

~~~sh
lake build Token.Stability.ResponseMargins Token
lake env lean -DwarningAsError=true Token/Stability/ResponseMargins.lean
~~~
