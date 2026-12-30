# Die zweite Entscheidung nach einer Rückkopplung

[Token.Stability.TokenReturn](../Token/Stability/TokenReturn.lean)
verbindet [Signallaufzeit](answer-delay.md) und den Vergleich zweier
Ausgabeentscheidungen in `Token.Stability.ContextPair`.

Zwei Texte A, B verlangen die Anfänge `ab` und `ba`. An der ersten
Entscheidung verzweigen wir den Zustand jedes Textes einmal mit dem Reiz
`a` und einmal mit `b`. Die vier Verläufe ergeben zu einem gemeinsamen
Zeitpunkt die Ausgangsvektoren `aa, ab, ba, bb`. Der erste Index steht
für den Text, der zweite für das tatsächlich eingespeiste Zeichen.
Keiner der vier Vektoren darf zur Erzeugung einer Antwort benutzt werden.

Für jeden Vektor ist `d` die Differenz der Ausgänge `a` und `b`.
Alle Größen haben dieselbe Einheit. Man kann Aktivitäten oder mit
demselben positiven Faktor skalierte Logits verwenden.

~~~
C = (d_ba + d_bb − d_aa − d_ab) / 4
R = (d_aa − d_ab + d_ba − d_bb) / 4
B = (d_aa + d_bb) / 2
~~~

* `C` misst die Wirkung eines Textwechsels auf den Abstand, gemittelt
  über die beiden möglichen ersten Ausgaben. Ein positives Vorzeichen
  wirkt in die für die zweite Stelle geforderte Richtung.
* `R` misst die Wirkung der zurückgeführten Ausgabe bei festem Text,
  gemittelt über beide Texte. Positiv entspricht einer relativen
  Begünstigung der Wiederholung.
* `B` misst die gemeinsame Bevorzugung eines der beiden Zeichen auf
  den richtigen Fortsetzungspfaden.

`contrast_eq` liefert `2(C−R)` für den gesamten Zuordnungskontrast
der beiden beabsichtigten Fortsetzungen. `margin_iff` charakterisiert
die Bedingung für einen Mindestabstand `m` an beiden Stellen des
Vergleichs exakt durch `C−R ≥ m+|B|`. Für zwei eindeutige Gewinner
im gesamten Vokabular müssen zusätzlich beide gegen sämtliche weiteren
Ausgänge gewinnen (`both_iff`). Falls `C ≤ R`, ist das Produkt der
beiden Softmax-Wahrscheinlichkeiten für die richtige zweite Stelle
höchstens 1/4 (`confidence`).

`early_row` wendet die lokale Ausbreitungsschranke an. Bei gleichem
Ausgangszustand, getrennten Ports und ohne direkte Eingabe-Ausgabe-Kante
hat ein geänderter Eingabereiz bis einschließlich Takt zwei keine
Wirkung auf den Ausgangsvektor. Also ist `R = 0` (`no_repetition`).
`C` kann bereits groß sein. Auch korrekte zweite Zeichen belegen damit
für sich noch keine Nutzung der eigenen ersten Ausgabe.

Die gemessenen Unterschiede betreffen vier kontrollierte Verläufe pro
Textpaar. Die Zerlegung ist eine Identität ohne Annahme einer linearen
Netzdynamik. Keiner der Sätze garantiert, dass `R` nach drei Takten
groß, nützlich oder überhaupt von null verschieden wird.
