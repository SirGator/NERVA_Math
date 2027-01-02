# E-34 Reihenfolge bei gleichen Zeichenhäufigkeiten

## Versuchsplan und Entscheidungskriterium

Wir prüfen ein direktes `NeuralTokenModel` mit 128 Zellen, 512 Synapsen
und dem 47-Zeichen-Alphabet aus E-33. Die Seeds 113, 157 und 211 starten
je Bedingung mit derselben Initialisierung und ohne Aufwärmtraining. Für
alle Modelle gelten Lernregel, Lernrate und Training des letzten Zeichens
aus E-33. Die Modellgröße ist für alle Läufe fest.

Jedes Präfix hat fünf Füllzeichen und eine Endung. Die gepaarten
Endungen `ab?` und `ba?` enthalten dieselben Zeichen und enden beide
auf `?`. In der direkten Kontrolle `?ab` und `?ba` zeigt das letzte
Zeichen die Reihenfolge bereits an. Die zwei Präfixe eines Paars teilen
sich ihren Füller. Ein fester Zufallsstrom mit Seed 3400 zieht 96
Trainingsfüller und 64 getrennte Prüffüller ohne Duplikate aus fünf
Stellen über `c` bis `w`.

Ein Batch enthält für genau einen Füller jedes Präfix zweimal und jedes
Zielzeichen `x` und `y` zweimal. In der Vorwärtswelt folgt `x` auf das
erste und `y` auf das zweite Präfix, in der Umkehrwelt gilt die andere
Zuordnung. In der Nullwelt erhält jedes Präfix einmal `x` und einmal
`y`. Damit sind Präfix- und Zielhäufigkeiten bereits innerhalb jedes
Batches gleich. Pro Seed, Endung und Welt gibt es einen eigenen Lauf.

Wir messen bei 0, 32, 96 und 384 Trainingszielen. Die ersten acht
Trainingsfüller bleiben für den Vergleich vor und nach den Updates fest.
Die 64 getrennten Prüffüller erscheinen ausschließlich in Vorhersagen.
Für jedes Paar messen wir

$$
D = \tfrac12\big[(z_{1,x}-z_{1,y})-(z_{2,x}-z_{2,y})\big].
$$

Für die Umkehrwelt drehen wir das Vorzeichen von $D$ um. Bei der
bedingten Erstwahl zählen wir getrennt für beide Zuordnungen, ob beide
Präfixe strikt für ihr Ziel stimmen. Ein Gleichstand zählt als Fehler
und wird zusätzlich ausgewiesen. Die vollständige NLL verwendet alle
47 Ausgaben. Für die Nullwelt nehmen wir den Mittelwert über beide
Zuordnungen und berichten bei Vergleichen auch die NLL zur jeweiligen
Zuordnung.

Primär gilt die Aufgabe mit gleicher Endmarke nach 384 Zielen auf den
64 getrennten Prüffüllern. Ein Seed besteht, wenn auf mindestens 48
derselben Paare beide Präfixe in beiden gegensätzlichen Welten korrekt
sind und jede Welt die Nullwelt bei ihrer jeweiligen Paar-Erstwahl
strikt übertrifft. Die Aufgabe besteht bei mindestens zwei der drei
Seeds. Dasselbe Kriterium gilt für die direkte Kontrolle. Alle früheren
Messpunkte, die Trainingsfüller, das Abstandsmaß und die NLL dienen der
Diagnose.

## Ergebnis

Beide Anordnungen verfehlen das Kriterium. Nach 32, 96 und 384 Zielen
bevorzugte jedes Modell innerhalb jedes Paars dasselbe der beiden
Zielzeichen für beide Präfixe. Das gilt für alle drei Welten, die acht
gesehenen und die 64 getrennten Füller. Es gab keine Gleichstände. Damit
erhielten alle drei Seeds jeweils **0 von 64** gemeinsamen Treffern auf
den getrennten Füllern und **0 von 8** auf den gesehenen. Bei Seed 113
passte die Initialisierung zufällig zu einer der beiden Zuordnungen
je Endung. Beide Welten starteten aus exakt denselben Vorhersagen.

Die Tabelle zeigt Mittelwerte der drei Seeds über die getrennten Füller.
Die Spalten für Vorwärts- und Umkehrwelt richten $D$ an der jeweiligen
Zuordnung aus. Die Nullwelt verwendet die ursprüngliche Definition von
$D$ und die über beide Zuordnungen gemittelte NLL in Nats je Ziel.

| Endung | Ziele | D vorwärts | D umgekehrt | D Null | NLL vorwärts | NLL umgekehrt | NLL Null |
|---|---:|---:|---:|---:|---:|---:|---:|
| `ab?` / `ba?` | 0 | +0,004128 | −0,004128 | +0,004128 | 3,862005 | 3,866133 | 3,864069 |
| `ab?` / `ba?` | 32 | +0,005517 | −0,003202 | +0,004308 | 3,778729 | 3,784428 | 3,781518 |
| `ab?` / `ba?` | 96 | +0,006481 | −0,002361 | +0,003907 | 3,422072 | 3,432174 | 3,426309 |
| `ab?` / `ba?` | 384 | −0,000318 | +0,004202 | +0,000814 | 2,131579 | 2,128852 | 2,130279 |
| `?ab` / `?ba` | 0 | −0,000143 | +0,000143 | −0,000143 | 3,847017 | 3,846874 | 3,846946 |
| `?ab` / `?ba` | 32 | −0,000025 | +0,000780 | −0,000517 | 3,766099 | 3,764168 | 3,765025 |
| `?ab` / `?ba` | 96 | +0,002676 | −0,001025 | +0,001748 | 3,421898 | 3,420875 | 3,420881 |
| `?ab` / `?ba` | 384 | +0,004305 | −0,009281 | +0,005528 | 2,130104 | 2,134882 | 2,131938 |

Die NLL sinkt auch in der Nullwelt um rund 1,73 Nats. Das ist mit dem
Lernen der häufigen Zielzeichen vereinbar. Der fehlende Treffergewinn
in der direkten Kontrolle lässt offen, ob das Modell unter anderen
Bedingungen die Reihenfolge aus seiner Aktivität auslesen kann. Der
Befund gilt für die getestete Lernregel, 128 Zellen und diese Budgets.

`Research.LocalDynamics.BalancedContext` zeigt, dass $D$ dem mittleren
NLL-Unterschied zwischen vertauschter und korrekter Zuordnung entspricht.
Ein positives $D$ allein erzwingt keine zwei korrekten Erstwahlen.
[Lean-Datei](../lean/Research/LocalDynamics/BalancedContext.lean)

## Nachträgliche Prüfung des schwachen Kontextsignals

Eine unveränderte Erstwahl kann eine kleine gerichtete Änderung
verdecken. Wir vergleichen deshalb auf jedem einzelnen Prüfpaar die
**gleich orientierten** Rohwerte D der drei Welten vor jeder
Vorzeichenumkehr. Gezählt wird, wie oft die strenge Reihenfolge
„Vorwärtswelt > Nullwelt > Umkehrwelt“ gilt. Die Spalte Δ zeigt
den Mittelwert von (D vorwärts − D umgekehrt)/2 auf den Rohwerten.

| Lernziele | Gleiche Endmarke, geordnet | Δ | Direkter Hinweis, geordnet | Δ |
|---:|---:|---:|---:|---:|
| 0 | 0/192 | 0 | 0/192 | 0 |
| 32 | 192/192 | +0,001157 | 192/192 | +0,000378 |
| 96 | 148/192 | +0,002060 | 128/192 | +0,000825 |
| 384 | 44/192 | +0,001942 | 32/192 | −0,002488 |

Die 192 Fälle entsprechen denselben 64 Füllern bei drei Modellstarts.
Bei 32 Lernzielen verschiebt die Zuordnung den Kontrast in beiden
Richtungen gegenüber der Nullwelt. Ein reines Häufigkeitsmodell würde
diese Ordnung bei gleichen Häufigkeiten nicht erzeugen. Das frühe
Signal bleibt über die späteren Updates nicht durchgängig erhalten
und reicht bei keinem Messpunkt für die geforderten richtigen
Paarentscheidungen. Die nachträgliche Auswertung ändert das
ursprüngliche Erfolgskriterium nicht.

## Reproduktion

```bash
python3 -B NERVA_Math/research/experiments/run_balanced_context.py .nerva-runs/e34-repeat
```

Der Runner verwendet die in E-33 festgelegten Git-Stände und dieselben
lokal gespeicherten Cargo-Abhängigkeiten. Er benötigt keine Textdateien
und keine Modellarchive. `pairs.tsv` enthält die Messungen je Füller,
`summary.json` die Aggregation und die Entscheidung nach dem obigen
Kriterium. Der Release-Build bestand zehn Tests. Ein zweiter Lauf
reproduzierte alle 5.184 Paarzeilen und die Zusammenfassung bytegenau.
