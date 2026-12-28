# Die Dauer einer Lernspur verändert die Verteilung der Lernbeispiele

Der [Versuch zur begrenzten Lernspur](https://github.com/SirGator/NERVA/blob/454b214/docs/research/local-eligibility-protocol.md)
vergleicht jedes Ereignis mit seinem jüngsten Gegenstück unter den
letzten $h$ Beobachtungen. Beide Vergleichszellen müssen ihre Seite
des Bezugswertes gewechselt haben. Wir betrachten unabhängige
Beobachtungen zweier unabhängiger binärer Signale mit
Aktivierungswahrscheinlichkeiten $p$ und $q$. Wir setzen richtige
Klassifikation und ein vollständig gefülltes Fenster ohne Löschung
oder Verbrauch voraus.

## Wahrscheinlichkeit und Richtung

Die [Rechnung in Lean](../src/NERVA/Development/Eligibility.lean)
verwendet für einen Gegenfall der Wahrscheinlichkeit $t$ die
Trefferwahrscheinlichkeit

$$H_h(t)=1-(1-t)^h=\sum_{i=0}^{h-1}(1-t)^i t.$$

Die Summanden stehen für den Abstand des jüngsten passenden
Ereignisses. Die Wahrscheinlichkeit steigt mit der Länge und ist
höchstens $ht$. Für ein Paar gegensätzlicher Zustände mit den
Einzelwahrscheinlichkeiten $a,b$ ist die unbedingte Masse beider
Richtungen $aH_h(b)+bH_h(a)$.

Bei einem Vorgänger ist die Masse jedes einzelnen gerichteten
Wechsels $p(1-p)q(1-q)$. Bei zwei möglichen Vorgängern ist der
Anteil der Paare zwischen zwei Einzelreizen an allen angenommenen
Paaren für $0<p,q<1$ bereits

$$r=\frac12+\frac{(1-2p)(1-2q)}{14}.$$

Bei $p=q=1/16$ ergibt sich $71/128$, bei $p=1/16$ und $q=15/16$
dagegen $57/128$. Die separate Berücksichtigung jedes passenden
zeitlichen Abstands hätte für jede Richtung die gleiche erwartete
Gesamtmasse $hp(1-p)q(1-q)$. Mehrere Paarungen desselben Reizes
bleiben statistisch abhängig. Diese Rechnung ist keine Aussage
über die Varianz oder die beste Lernregel.

## Bedeutung für die Zellantwort

Bei Berücksichtigung beider Seiten eines Paars ist jeder einzelne
Kanal weiter in genau der Hälfte der Beobachtungen aktiv. Unter
den Voraussetzungen des [idealen Gleichgewichts](../src/NERVA/Development/LocalDecorrelation.lean)
mit ruhigem Ursprung, Zielmittel $\rho>0$ und verschwindenden
Kovarianzen liegen beide Einzelantworten bei $\rho/r$ und die
Doppelantwort bei null. Für $0<r<1$ beträgt der Abstand der
Einzelantwort zur Entscheidungsschwelle $\rho$ damit

$$\frac{(1-r)\rho}{r}.$$

Eine längere Lernspur kann also die Häufigkeit von Lerngelegenheiten
und die theoretische Entscheidungsreserve zugleich ändern. Der
Beweis liefert keine Konvergenzgarantie für das endliche Netz
mit verrauschten Amplituden und verzögerten Gewichtsänderungen.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Development/Eligibility.lean
lake build NERVA Token
~~~
