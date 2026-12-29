# Welche Fehlentscheidungen könnte eine feste Ausgangsverschiebung beheben?

Im Versuch zur [Rollenwahl](https://github.com/SirGator/Nerva-Token/blob/34ae013/docs/benchmarks/dialog-roles-order.md)
soll bei zwei Reizen und einer späten Zahl einmal die erste, einmal
die zweite Stelle gewinnen. Die beiden Reihenfolgen sind gleich häufig.
Ein einzelner Ausgang kann für ein bestimmtes Paar bevorzugt sein.
Wir prüfen rechnerisch, ob eine feste Verschiebung je Ausgabeneuron
alle beobachteten Vergleiche ermöglichen könnte. Es wird keine Korrektur
im Modell verwendet.

Für `AB1, AB2, BA1, BA2` betrachten wir viermal den Unterschied
„Logit von A minus Logit von B“, bezeichnet mit x, y, u, v. Die
gewünschten Vorzeichen sind +, −, −, +. Für einen strikten
Mindestabstand m braucht die Differenz t zweier konstanter Verschiebungen
genau das offene Intervall

\[
 m-\min(x,v)<t<-m-\max(y,u).
\]

Die Breite dieses Intervalls ist zweimal der gemittelte
Wechselwirkungseffekt abzüglich zweimal m und der halben Summe
der beiden Spannweiten. Ein positiver Effekt kann also selbst bei
frei wählbarer Verschiebung zu klein sein.

## Über mehrere Paare

Auf dem Kreis A → F → C → B → E → D → A muss jede Verschiebung
für beide Nachbarn dieselbe sein. Die Differenzen entlang des Kreises
summieren sich zu null. Der Satz `cycle_iff` zeigt, dass genau zwei
Prüfungen genügen, wenn es sich um einen einzelnen einfachen Kreis handelt.

1. Jedes Intervall hat positive Breite.
2. Die Summe der unteren Grenzen liegt strikt unter null und die
   Summe der oberen Grenzen strikt darüber.

`path_iff` beweist dies für einen Pfad mit festen Endwerten per
Induktion. Der geschlossene Fall setzt Anfang und Ende gleich.
Bei mehreren Kreisen oder zusätzlichen Kanten ist der Test eines
einzelnen Kreises nur eine notwendige Bedingung für die Gesamtlösung.
Ein Bestehen garantiert den Sieg gegen den jeweils anderen
Buchstaben. Weitere konkurrierende Ausgabeneuronen benötigen eigene
Prüfungen. Allgemeine Änderungen trainierter Biasparameter in einem
rekurrenten Graphen können auch seine Dynamik verändern. Der Satz
betrifft allein additive Verschiebungen der beobachteten Werte.

[Lean-Quelle](../src/NERVA/Dynamics/RoleCycle.lean)

~~~sh
lake build NERVA.Dynamics.RoleCycle
lake env lean -DwarningAsError=true src/NERVA/Dynamics/RoleCycle.lean
~~~
