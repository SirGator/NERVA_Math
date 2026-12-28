# Lokale Empfindlichkeit aus der Steigung der eigenen Abgabe

Der [Versuch](https://github.com/SirGator/NERVA/blob/c4d0a15/docs/research/local-sensitivity-protocol.md)
benutzt eine einzige vorgeschaltete erregende Synapse pro Kanal.
Der Rezeptor überträgt bei jedem aktiven Reiz denselben positiven
Strom x, bei Ruhe null. Die Empfängeraktivität ist u = wx. Gesucht
ist eine lokale Anpassung bei unbekanntem x. Die Zelle nutzt die
Steigung ihrer eigenen [Übertragung F](drive-range.md).

Der [Lean-Beweis](../src/NERVA/Development/Sensitivity.lean) betrachtet
die bestehende Paarungsregel mit Schrittweite eins. Im Fenster mit
aktivem Anteil p und Regularisierung ε > 0 gilt vor Begrenzung

$$u' = u + \alpha F'(u), \qquad \alpha = \frac{p x^2}{p x^2 + \varepsilon}.$$

Auf dem Ast 0 ≤ u ≤ 4 liegt F'(u) zwischen (4 − u)/8 und (4 − u)/2.
Darum bleibt bei positivem x die Aktivität auf diesem Ast und nimmt
bis zum Maximum streng zu, sofern das Fenster aktive Reize enthält.
Für jedes endliche Fensterprotokoll folgt

$$0 \le 4-u_n \le (4-u_0)\prod_{j=0}^{n-1}(1-\alpha_j/8).$$

Stille Fenster ändern das Gewicht nicht. Reicht die Gewichtskappe
mindestens bis 4/x, bleibt die Projektion inaktiv. Die Steigungsregel
benötigt den Wert vier nicht als Lernsignal. Die Stelle des Maximums
folgt aus der gewählten Form von F. Die Rechnung behandelt konstante
aktive Reize in exakter Arithmetik. Die Anpassung bei veränderlichen
Amplituden und die Leistung der nachgeschalteten E/I-Schaltung sind
eigene Fragen.

Die [Schranke nach einem Wechsel](local-recovery.md) behandelt eine
relative Korrektur von beiden Seiten des Maximums.
