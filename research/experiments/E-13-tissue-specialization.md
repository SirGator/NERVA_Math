# E-13 · Zeitliche Spezialisierung zweier Gewebe

[Stufe 4](E-12-overlapping-cues.md) · [Versuchscode](tissue_specialization.py)

## Modell

Vier gemeinsame Hinweisneuronen speisen zwei gleich aufgebaute
Gewebe. Jedes Gewebe hat vier Empfänger mit je vier plastischen
Eingängen und vier erregende oder hemmende Relais wie in E-12.
Das Netz hat damit zwanzig Neuronen. Beide Gewebe haben dieselbe
anfängliche Gewichtsmatrix, dieselben Hinweisverbindungen und
dieselbe Folge späterer äußerer Eingänge.

Auf jeden Hinweis folgen zwei Reiztakte. Im ersten Folgetakt
erhalten die Empfänger für Hinweise 1 und 2 den hohen Beitrag
13/16, sofern ihr jeweiliger Hinweis aktiv war. Im zweiten
Folgetakt gilt dasselbe für Hinweise 3 und 4. Jeder andere
aktive Hinweis trägt 3/16 zum jeweiligen Reiz bei. Alle
Empfänger in beiden Geweben sehen beide Reiztakte. Die
Lernregel erhält weder die Rollengruppen noch Sollgewichte.
Ein Gewebe verwendet den ersten Folgetakt für seine lokale
Referenzmessung, das andere den zweiten. Im jeweiligen
Messtakt wird sein Rücklauf kurz unterbrochen. Der messende
Kontakt vergleicht den lokalen Messwert mit dem
Potenzialzuwachs beim ursprünglichen Hinweis.

## Vorab festgelegte Prüfung

Ein Trainingsfenster enthält die sechs Zweierkombinationen aus
E-12. Auf jede Kombination folgen die beiden Reiztakte und sechs
stille Takte. Das Gewicht bleibt innerhalb des Fensters konstant.
Die Taktzustände laufen weiter. Jede Trainingsphase erhält 4096
Fenster, die anfänglichen Gewichte sind 1/4, und die Lernrate
beträgt 1/4. Die Referenzmessung bleibt extern terminiert.

Die zehn in beiden Phasen ungezeigten Prüfmuster aus E-12
werden bei eingefrorener Plastizität und aktivem Rücklauf
geprüft. Ein Empfänger meldet seinen Hinweis bei
einem aktuellen Potenzialzuwachs von mindestens 25/32.
Das liegt zwischen dem größten Zuwachs ohne zugeordneten
aktiven Hinweis (3/4) und dem kleinsten mit ihm (13/16).
Die Prüfläufe beginnen jeweils als Kopie des erreichten
Zustands, sodass sie kein nachfolgendes Training beeinflussen.

- **Getrennte Plastizität:** Beide Gewebe müssen in ihren
  zugewiesenen Zeitfenstern zusammen 10/10 vollständige
  Hinweisgruppen erkennen. Jede Gewichtsmatrix muss ihren
  durch das Zeitfenster gegebenen Zielbeitrag bis auf 0,005
  treffen. Beide Gewebe müssen in der Gegenrolle schlechter
  abschneiden.
- **Gekoppelte Gewichte:** Beide Gewebe verwenden dieselben
  plastischen Gewichte. Die Aktualisierung mittelt die
  Evidenz beider Messzeitpunkte je Kontakt. Bei unveränderter
  Anatomie, Beobachtung und Auslese muss diese Kontrolle
  mindestens eines der zehn gemeinsamen Prüfmuster verfehlen.
- **Gleiches Messfenster:** Bei getrennter Plastizität und
  gemeinsamem ersten Messfenster müssen die Gewichtsmatrizen
  gleich bleiben. Beide Gewebe sollen die frühe Rolle
  übernehmen, sodass die zweite Rolle unbesetzt ist.
- **Zeitfenstertausch:** Die beiden Referenzmessungen werden
  vertauscht. Gewichte, Eingänge und physische Verbindungen
  laufen aus dem erreichten Zustand weiter. Die Rollen
  müssen sich umkehren und erneut 10/10 erreichen. Eine
  eingefrorene Kopie bekommt dieselbe zeitliche Umschaltung
  und dieselben Lernfenster. Sie muss mindestens ein
  Prüfmuster der neuen Zuordnung verfehlen und ihre alte
  Zuordnung behalten.

## Lean und Messung

[Lean-Modul](../lean/Research/LocalDynamics/TissueSpecialization.lean).
`sample_at_window_after_unsilenced_tick` beweist, dass die lokale
Messung bei der Unterbrechung im ausgewählten Takt den jeweiligen
äußeren Eingang ergibt. Das gilt auch, wenn ein früherer Reiz
und ein aktiver Rücklauf bereits den Membranzustand verändert haben.

Für die sechs Zweierkombinationen sei `P(w, a)` der summierte
quadratische Fehler eines Beitragsvektors `w` gegenüber dem
Zielvektor `a`. `shared_loss_decomposition` beweist für die
Ziele `a` und `b` der beiden Zeitfenster

```text
P(w, a) + P(w, b) = 2 P(w, (a + b)/2) + P(a, b)/2.
```

Der beste gemeinsame Beitragsvektor liegt genau in der Mitte.
Für jede Empfängerrolle unterscheiden sich die Ziele in genau
einem Beitrag um 5/8. Drei der sechs Paare enthalten diesen
Hinweis. Der nicht vermeidbare quadratische Fehler über
beide Zeitfenster beträgt daher mindestens
`3 · (5/8)² / 2 = 75/128` je Empfänger und `75/32 = 2,34375`
über alle vier Empfänger. Der Versuch mit gekoppelten Gewichten
erreichte diese Untergrenze bis zur ausgegebenen Präzision.
Für getrennte Gewichte bestimmt jedes Zeitfenster eindeutig
seinen eigenen fehlerfreien Beitragsvektor.

Aufruf aus `NERVA_Math` über `python3 -B research/experiments/tissue_specialization.py`.
Ein gemeinsamer Treffer erfordert die genaue Rollenmenge in
beiden Geweben. Die Einzelzahlen geben Treffer je Gewebe an.
Ein leeres Prüfmuster zählt mit, wenn beide Ausgaben leer sind.

| Bedingung | Gemeinsame Treffer | Je vorgesehene Rolle | Je Gegenrolle | Maximaler Beitragsfehler |
| --- | ---: | --- | --- | ---: |
| Getrennte Plastizität | 10/10 | 10/10, 10/10 | 1/10, 1/10 | 2,39 × 10⁻⁸ |
| Gekoppelte Gewichte | 1/10 | 3/10, 3/10 | 3/10, 3/10 | 0,313 |
| Beide im frühen Messfenster, Prüfung auf beide Rollen | 1/10 | 10/10, 1/10 | 1/10, 10/10 | 0,625 |
| Zeitfenstertausch mit Plastizität | 10/10 | 10/10, 10/10 | 1/10, 1/10 | 2,54 × 10⁻⁶ |
| Zeitfenstertausch, eingefroren | 1/10 | 1/10, 1/10 | 10/10, 10/10 | 0,625 |

## Grenzen und Bezug zu NERVA

Die empfangenen äußeren Reize und die Startgewichte sind
identisch. Die extern terminierten Messfenster liefern die
anfängliche Asymmetrie. Die Funktionszuordnung entsteht über
die plastischen Gewichte und lässt sich aus einem fortgesetzten
Zustand umkehren. Die Gewebe wählen ihre Messzeitpunkte nicht
selbst. Sie kombinieren ihre Ausgaben über eine gemeinsame
Bewertung. Eine direkte Kopplung zwischen den Geweben ist
dafür in diesem Modell nicht vorgesehen.

[EFR-01](../../../NERVA_Modell/research/regionalization/RESULTS.md)
lieferte in größeren Regionen zunächst eine starke selektive
Ausfallwirkung. Beim Vergleich von Zellen mit passendem
Sensorzugang schrumpfte der Kontrast und das Intervall
schloss null ein. Beim gezielten Schnitt zwischen den Gruppen
zeigte sich gegenüber dem Schnitttest mit gleicher
Zielverteilung kein zusätzlicher selektiver Ausfall.
[LR-0016](../investigations/LR-0016.md) und
[LR-0019](../investigations/LR-0019.md) dokumentieren
gelernte getrennte Pfade in kleinen Netzen mit vorgegebenen
Hemmgruppen. Neunundzwanzig Tests der archivierten
Regionalisierungs- und Läsionslogik bestanden an lokalen
Testfällen. Es gab keinen neuen Debian-Lauf.
