# Welche Veränderung gehört zum Netz, welche zur Erfahrung?

[CrossedLearning.lean](../src/NERVA/Development/CrossedLearning.lean)
behandelt eine vollständige Kreuzung zweier Netzbedingungen mit zwei
Erfahrungsbedingungen. Ein Eintrag kann die Leistung eines Graphen
oder den Gewinn durch eine Lernregel bei genau dieser Netzbedingung
und Erfahrung messen. Im [Versuch zur Korrektur von Anweisungen](https://github.com/SirGator/Nerva-Token/blob/f177b95/docs/benchmarks/dialog-words-rule-factors-protocol.md)
fließen auch die späteren Testpaare in die Erfahrungsbedingung ein.

| | Erfahrung 1 | Erfahrung 2 |
| --- | ---: | ---: |
| Netz 1 | A | B |
| Netz 2 | C | D |

Wir bezeichnen mit G die mittlere Differenz zwischen den Netzen, mit
E die mittlere Differenz zwischen den Erfahrungen und mit I die halbe
Differenz der beiden Netzeffekte.

\[
 G=(A+B-C-D)/2,\quad E=(A-B+C-D)/2,\quad I=(A-B-C+D)/2.
\]

## Was zwei übliche Versuchsreihen offenlassen

Wenn die erste Reihe A und die zweite D ergibt, kennen wir nach
`diagonals` nur die Summe G+E = A−D. Die gesuchte Differenz G−E ist
genau B−C. Sie hängt ausschließlich von den beiden gekreuzten
Bedingungen ab.

`diagonal_ambiguity` zeigt für reelle Messgrößen und A ≥ D, dass
bei gegebenem A und D **jede** Aufteilung des beobachteten Abstands
in G = t(A−D) und E = (1−t)(A−D) für 0 ≤ t ≤ 1 möglich ist.
Dafür reichen B und C innerhalb des beobachteten Intervalls, selbst
wenn man I = 0 voraussetzt. Bei ganzzahligen Trefferzahlen ist die
Auswahl möglicher Zwischenwerte eingeschränkt. Die beiden Extreme
bleiben auch dort möglich.

## Wann trägt ein Vorteil unter beiden Bedingungen?

`robust_graph` und `robust_experience` beschreiben die kleinere
der beiden passenden Differenzen. Ein Netz hat auf beiden
Erfahrungsplänen mindestens m Vorsprung genau dann, wenn
G ≥ m + |I| gilt. Entsprechend braucht ein Erfahrungsplan
E ≥ m + |I|. Ein hoher Mittelwert allein garantiert keine
Mindestleistung nach der Änderung der anderen Bedingung.

## Wie viel erklärt die Netzidentität allein?

`centered_energy` zerlegt die Summe der vier quadrierten Abweichungen
vom Gesamtmittel in G² + E² + I². Wer nur das Netz kennt und für
seine zwei Erfahrungen denselben Wert vorhersagt, behält selbst
bei optimalen Vorhersagen mindestens E² + I² quadratischen Fehler.
`graph_only_error` gibt dafür eine exakte Zerlegung an.
Die beiden Zeilenmittel erreichen die Schranke.

Das sind endliche Identitäten über konkrete Beobachtungen. Sie
begründen keine Annahme über statistische Unabhängigkeit, künftige
Aufgaben oder die Ursache eines Unterschieds in einzelnen Zellen.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Development/CrossedLearning.lean
lake build NERVA Token
~~~
