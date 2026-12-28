# Übertragungsbereich bei lokalem Wachstum

[DriveRange.lean](../src/NERVA/Dynamics/DriveRange.lean) betrachtet das
bestehende weiche Routing bei Bias 2 und Verstärkung −1/2. Die Quelle
mit Aktivität u überträgt vor dem Gewicht den Strom

$$F(u) = u / (1 + \exp(u/2 - 2)).$$

* Die Ableitung verschwindet bei 4. Bis dahin steigt F streng, danach
  sinkt F streng. Der größte Wert ist 2.
* Bei einem nominellen Reiz von 4 und einer durch 2 geteilten
  Eingangsverbindung bleibt für jede relative Reizstärke von 0,7 bis
  1,3 die ankommende relative Stärke zwischen 0,9 und 1. Das gilt auch
  zwischen den Messpunkten. Für die Endpunkte werden Schranken für
  die Exponentialreihe mit vier Summanden und Restglied verwendet.
* Auf inneren Zellen unterhalb des Maximums bleibt die Ordnung der
  Eingangssignale erhalten. Bei nichtnegativen Gewichten und gleicher
  Ordnung von Ruhe zu Einzelreiz und vom anderen Einzelreiz zum
  Doppelreiz kann die Ausgangszelle beide Einzelreize nicht strikt
  von Ruhe und Doppelreiz trennen.

Für den [Framework-Versuch](https://github.com/SirGator/NERVA/blob/1207631/docs/research/local-amplitude-protocol.md)
liegen bei der weichen Variante die inneren ReLU-Aktivitäten unter
2,8. Das folgt aus zwei Eingängen mit Gewicht jeweils unter 1,4 vor
der Anpassung und nichtpositivem Bias. Die Übertragung an den Eingängen
kann Schwankungen verkleinern. Die resultierende Fehlerrate und die
Entstehung funktionaler Hemmung sind experimentelle Fragen.
