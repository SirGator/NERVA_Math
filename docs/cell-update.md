# Welche früheren Zustände kann eine einzelne Zelle trennen?

[CellUpdate.lean](../src/NERVA/Dynamics/CellUpdate.lean) untersucht
den [gemeinsamen Übergang von NERVA](https://github.com/SirGator/NERVA/blob/7f6a501/docs/research/cuda-activity.md).
Die Rechnung gilt über den reellen Zahlen für tanh und einen skalaren
Zustand x. Der Reiz z ist die Summe aus synaptischem und äußerem Strom
vor dem intrinsischen Bias. Die Gleichungen lauten

~~~text
u = sigmoid(r x + a z + c)
v = tanh(m x + z + b)
y = (1 − u) x + u v
~~~

`bounded` beweist die Invarianz von [−1,1]. `pullback` zeigt für
gleichzeitige differenzierbare Änderungen von x, z, m, b, r, a und c
die sieben Ableitungsbeiträge des Rückwärtslaufs. Das setzt den
gewählten Zweig der vorgeschalteten Freigabe und Übertragung voraus.

## Wann die Reihenfolge erhalten bleibt

Für m ≥ 0 und |r| ≤ 1/2 ist die lokale Ableitung nach x bei festem
Strom mindestens (1 − u)². Wegen |v − x| ≤ 2 kann der vom vorherigen
Zustand abhängige Anteil die Reihenfolge in diesem Bereich nicht
umkehren. `no_diagonal` schließt damit die Trennung zweier Diagonalen
der vier Kombinationen von zwei Vorgeschichten und zwei Strömen
durch eine einzige Schwelle aus. Daraus folgt keine untere Grenze
für die Qualität des Langzeitgedächtnisses. Die Ableitung kann über
viele Schritte klein werden.

Für m = 0 gilt der Ausschluss sogar bei beliebig großem |r|.
`threshold_additive` zeigt dafür, dass sich y − t nach Multiplikation
mit einem positiven Faktor in einen Beitrag nur von x und einen
Beitrag nur von z zerlegen lässt. Die Summen beider Diagonalen sind
dann gleich. Sie können nicht auf entgegengesetzten Seiten von null
liegen.

## Was bei gemeinsamem Einfluss möglich ist

`diagonal_witness` beweist ein konkretes Beispiel mit m = 1, b = 0,
r = a = 8 und c = 6. Die Werte x = 1/4 und 3/4 treffen auf z = −5/4
und −3/4. Die beiden Diagonalen liegen auf verschiedenen Seiten von
null. Der Beweis setzt zwei frühere Zustände und hemmende Ströme
voraus. Ob diese Zustände aus einer bestimmten Reizfolge entstehen
oder durch Training gelernt werden, muss gesondert geprüft werden.
Auch ein Netz aus mehreren Zellen oder weiteren synaptischen Zuständen
unterliegt den Ausschlüssen für eine isolierte Zelle nicht automatisch.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/CellUpdate.lean
lake build NERVA Token
~~~

Die [Grenzen bei hoher Aktivität](output-saturation.md) führen die
lokale Ableitung bis zur Konkurrenz zweier direkter Ausgänge fort.
