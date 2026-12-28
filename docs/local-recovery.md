# Erholung von beiden Seiten des Übertragungsmaximums

Im [Versuch mit einem Reizwechsel](https://github.com/SirGator/NERVA/blob/cd8221b/docs/research/local-recovery-protocol.md)
kann eine vorher passende Eingangssynapse den Empfänger nach einem
Sprung zu stark antreiben. Die [frühere Schranke](local-sensitivity.md)
benötigte einen Beginn auf dem ansteigenden Ast der Übertragung.
Der [neue Beweis](../src/NERVA/Development/Recovery.lean) gilt für
jede anfängliche Aktivität $u=wx\geq0$. Dabei bezeichnet $w$ das
erregende Gewicht und $x>0$ die Abgabe des aktiven Rezeptors.

Für die Übertragung $F(u)=u\,a$ mit $a=\sigma(2-u/2)$ nimmt die
lokale Regel die Korrektur

$$C(u)=\frac{1-u(1-a)/2}{2},\qquad F'(u)=2a\,C(u).$$

Beide Korrekturen verschwinden bei vier und haben dort dieselbe
Ableitung $-1/4$. In großer Entfernung oberhalb des Maximums kann
der kleine Faktor $a$ die Anpassung mit $F'$ stark bremsen.
Die Implementierung kann $C$ direkt auswerten. Sie benötigt
keine Division durch den kleinen Faktor.

## Der entscheidende Schritt

Eine Sekante der logistischen Funktion liefert
$a-1/2=t(4-u)/2$ mit $0\leq t\leq1/4$. Obwohl $u$ beliebig groß
sein darf, gilt $ut=4t+1-2a\leq2$. Somit gilt

$$C(u)=c(4-u),\qquad c=\frac{1+ut}{8}\in[1/8,3/8].$$

Mit der [Paarungsregel](local-sensitivity.md), aktivem Anteil $p$
und $\varepsilon>0$ folgt bei konstanter aktiver Stärke

$$u'=u+\alpha C(u),\qquad
\alpha=\frac{p x^2}{p x^2+\varepsilon}.$$

Die neue Aktivität liegt zwischen der alten und vier. Bei einer
Gewichtskappe $L\geq4/x$ bleibt ein Gewicht aus $[0,L]$ innerhalb
dieses Intervalls. Für beliebige aufeinanderfolgende Fenster gilt
mit $R_x=\prod_j(1-\alpha_j/8)$ die Schranke
$|u_n-4|\leq R_x |u_0-4|$. Stille Fenster erhalten das Gewicht.

## Ein zweiter Abschnitt

Ändert sich nach dem ersten Abschnitt die aktive Abgabe von $x$
auf $y>0$ mit $Ly\geq4$, so gilt am Ende beider Abschnitte

$$|u_{\mathrm{Ende}}-4|\leq R_y\bigl(R_x |u_0-4|+L|y-x|\bigr).$$

Die Zustandserhaltung liefert den Term $L|y-x|$, da das Gewicht
beim Wechsel erhalten bleibt. Die beiden Abschnitte dürfen
unterschiedliche Fensterlängen und Anteile aktiver Beobachtungen
haben. Die Rechnung behandelt reelle Zahlen, eine einzige
Eingangssynapse und konstante aktive Stärke innerhalb eines
Abschnitts. Zusätzliche Eingänge, streuende Reize im selben Fenster,
Rundungsfehler und die Leistung der späteren Schaltung sind damit
weiter offen.
