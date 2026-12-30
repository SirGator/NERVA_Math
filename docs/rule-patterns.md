# Wirkt dieselbe Auswahlregel über verschiedene Formulierungen hinweg?

[RulePatterns.lean](../src/NERVA/Dynamics/RulePatterns.lean) definiert eine Messung für die [16 Anweisungen zur Wortwahl](https://github.com/SirGator/Nerva-Token/blob/c0d6b0d/docs/benchmarks/dialog-words-rule-combinations.md). Jeder Messpunkt gehört zum gleichen Zeitpunkt und derselben Neuronengruppe. Sobald die Inhaltswörter vorliegen, halten wir auch ihre Identität und Reihenfolge fest. Die Analyse verändert die Ausgaben nicht.

## Zwei getrennte Kontraste

Die vier Verben und vier Positionswörter sind so nummeriert, dass gleiche Parität die Wahl des ersten Wortes verlangt. Für jede Zelle sei z(i,j) ihre Aktivität bei Verb i und Positionswort j. Alle zweiten Indizes laufen modulo vier. Wir vergleichen zwei disjunkte Hälften der Aufgaben.

- `common` bildet C = Σᵢ (z(i,i) − z(i,i+1)) / 8.
- `other` bildet U = Σᵢ (z(i,i+2) − z(i,i+3)) / 8.

In jeder Hälfte begegnet jedes Verb und jedes Positionswort einmal mit jedem Vorzeichen. `cancel` zeigt, dass jede additive Änderung der Form v(i) + k(j) beide Kontraste unverändert lässt. Das schließt auch einen konstanten Versatz ein. Eine nichtlineare Reaktion auf die beiden Wörter kann dagegen beitragen, selbst wenn sie für die Antwort unbrauchbar ist. Welche der 16 Kombinationen tatsächlich im Training vorkamen, muss für jedes Experiment getrennt ausgewiesen werden.

## Gemeinsame und abweichende Anteile

Für die gewählte Population seien C und U Vektoren. `agreement` misst

\[
 \rho=\frac{2\langle C,U\rangle}{\|C\|^2+\|U\|^2}.
\]

Sind beide Vektoren null, setzen wir ρ auf null. Bei nur einem verschwindenden Vektor ist das Ergebnis ebenfalls null. Deshalb sollte man die Größen der Kontraste zusätzlich angeben.

Für den gemeinsamen Anteil P = (C + U) / 2 und den wechselnden Anteil D = (C − U) / 2 beweist `decompose`

\[
 \rho=\frac{\|P\|^2-\|D\|^2}{\|P\|^2+\|D\|^2}.
\]

`positive_iff` und `bounded` zeigen, dass der Wert genau dann positiv ist, wenn die gemeinsame Komponente mehr quadratische Energie trägt. Er liegt zwischen −1 und 1. Gleichgerichtete Muster verschiedener Stärke erreichen dabei weniger als 1.

Ein positiver Wert vor den Inhaltswörtern zeigt eine Übereinstimmung der beiden Rollenunterschiede. Ob die spätere Auswahl davon abhängt, erfordert einen Eingriff ins Netz. Zur Frage, unter welchen Annahmen geübte Antworten eine unbekannte Kombination eindeutig bestimmen, siehe [Regelkombinationen](rule-combinations.md).

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/RulePatterns.lean
lake build NERVA Token
~~~
