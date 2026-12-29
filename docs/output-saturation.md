# Warum zwei stark aktive Ausgänge schwer zu trennen sind

Im ersten Versuch mit deutschen Jahresfragen gewinnen dieselben
Ausgabeneuronen an vielen aufeinanderfolgenden Zeitpunkten. Welche
Folgen hat es, wenn zwei Antwortkandidaten gleichzeitig fast maximal
aktiv sind? Die folgende Rechnung betrifft die bereits verwendete
[Zellregel](cell-update.md) und die direkten Ausgabeports.

## Einfluss des letzten Eingangsstroms

[CellSaturation.lean](../src/NERVA/Dynamics/CellSaturation.lean)
verwendet die stetige Aktivität x, den Eingangsstrom z und die
fünf Zellparameter r, a, c, m und b. Die Rechnung gilt für |x| ≤ 1.

~~~text
u = sigmoid(r x + a z + c)
v = tanh(m x + z + b)
y = (1 − u) x + u v

∂y/∂z = u (1 − v²) + (v − x) u (1 − u) a
~~~

`current_deriv` folgt aus der vollständigen lokalen Ableitung.
`saturation_parts` begrenzt beide Beiträge über die beobachtbare
Aktivität y. Für y nahe 1 ist die verbleibende Differenz

~~~text
1 − y = (1 − u) (1 − x) + u (1 − v).
~~~

Deshalb gilt u (1 − v²) ≤ 2 (1 − y). Außerdem ist
|v − x| ≤ (1 − v) + (1 − x). Multipliziert mit u (1 − u) ergibt
sich höchstens 1 − y. Dieselbe Rechnung für −x und −v liefert die
andere Seite. Zusammen folgt `current_sensitivity`.

~~~text
|∂y/∂z| ≤ (2 + |a|) (1 − |y|).
~~~

Die Grenze hängt weder von einer festen Öffnung des Gates noch von
der Annahme ab, dass x und v ähnlich sind. Für y ≥ 0,999, |a| ≤ 4,2
und T = 0,02 zeigt `recent_logit` daher |∂(y/T)/∂z| ≤ 0,31.
Zustandsänderungen über frühere Takte, andere Zellen oder weitere
Wege zu einem Parameter haben eigene Ableitungsbeiträge. Über die
Gesamtnorm eines Trainingsgradienten folgt daraus keine Aussage.

## Konkurrenz bei gemeinsamer Temperatur

[OutputSaturation.lean](../Token/Memory/OutputSaturation.lean)
untersucht die bereits definierte `DirectPorts.probability`.
Die stärkste zulässige Aktivität des Ziels i sei 1. Gibt es einen
anderen Ausgang j mit Aktivität mindestens 1 − ε, so gilt bei T > 0

~~~text
p(i) ≤ 1 / (1 + exp(−ε / T)).
~~~

`competitor_bound` verwendet den vollständigen Nenner und behält
für seine untere Schranke die Beiträge von i und j. Bei ε = 0,001
und T = 0,02 ist p(i) ≤ 20/39 < 0,513. `competing_dialogue` beweist
diese rationale Schranke mit exp(t) ≥ 1 + t. Ein sehr aktiver
Konkurrent genügt. Die Wahrscheinlichkeit kann durch alle übrigen
Ausgänge weiter sinken.

Eine höhere oder niedrigere positive Temperatur lässt bei gegebenen
Aktivitäten die Reihenfolge unverändert (`DirectPorts.ranking`).
Bei erneutem Training kann sie die Gradienten und damit den erlernten
Graphen verändern. Die Resultate betreffen reelle Arithmetik. Sie
beschreiben weder die Rundung auf der GPU noch die Ursache einer
beobachteten Sättigung.

~~~sh
lake build NERVA Token
lake env lean -DwarningAsError=true src/NERVA/Dynamics/CellSaturation.lean
lake env lean -DwarningAsError=true Token/Memory/OutputSaturation.lean
~~~
