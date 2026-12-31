# E-12 · Überlagerte Hinweise in einem Netz aus zwölf Neuronen

[Stufe 3](E-11-relay-feedback.md) · [Versuchscode](overlapping_cues.py)

## Modell

Vier binäre Hinweisneuronen treiben vier Empfänger über je vier
plastische Kontakte. Zu jedem Empfänger gehört ein Relais mit
Rücklauf im nächsten Takt. Zwei Relais wirken erregend und zwei
hemmend. Der Betrag des Rücklaufs ist 1/8, die Relaisschwelle
beträgt 1/5, und die Refraktärzeit dauert einen Takt. Der
Leckfaktor beträgt wie in E-11 ein Viertel. Das ergibt zwölf
Neuronen mit gemeinsam genutzten Hinweisquellen.

Ein Empfänger soll einen bestimmten der vier Hinweise erkennen.
Die Zuordnung der Empfänger zu Hinweisen ist permutiert. Der
spätere äußere Eingang summiert 11/16 für den jeweils zugeordneten
aktiven Hinweis und 3/16 für jeden weiteren aktiven Hinweis.
Die Plastizität bekommt diese Zuordnung nicht übergeben. Sie
verwendet den aktuellen summierten Potenzialzuwachs, den einzelnen
synaptischen Beitrag und die lokale Messung im Folgetakt aus E-10.
Alle Gewichte starten bei 1/4. Die Lernrate bleibt 1/4.

Die Referenzmessung setzt nach jedem Hinweis für genau einen
Takt den Rücklauf zum Empfänger aus. Der äußere Eingang bleibt
dabei wirksam. In der Kontrollgruppe bleibt der Rücklauf auch bei
dieser Messung aktiv. Der gezielte Eingriff ist Teil des
Versuchsaufbaus und wird von außen festgelegt.

## Vorab festgelegte Prüfung

Ein Trainingsfenster enthält sechs Präsentationen. Bei jeder
Präsentation sind zwei Hinweise gleichzeitig aktiv. Der spätere
Reiz folgt einen Takt danach, dann folgen sechs stille Takte.
Die Membran- und Relaiszustände laufen weiter. Das Gewicht bleibt
im Trainingsfenster fest. Pro eingehendem Kontakt wird der
Mittelwert der sechs Evidenzwerte gebildet.

- **Vollständig überlagert:** Alle sechs möglichen Paare werden
  je einmal gezeigt. Die Referenzmessung erfolgt mit unterbrochenem
  Rücklauf.
- **Rücklauf aktiv:** Dieselben sechs Paare werden im selben Takt
  gezeigt. Die Messung erfolgt bei geschlossenem Rückweg.
- **Fest gekoppelt:** Nur die Paare 1+2 und 3+4 werden gezeigt,
  jeweils dreimal. Jeder Hinweis ist damit gleich oft aktiv wie
  bei vollständiger Paarung. Der Rücklauf ist für die Messung
  unterbrochen.
- **Eingefroren:** Vollständige Paarung und Referenzmessung mit
  unterbrochenem Rücklauf bei Lernrate null.

Jede Gruppe erhält 4096 Trainingsfenster. Das ist ein vorab
festes Rechenbudget. Danach wird die Plastizität angehalten.
Alle Gruppen durchlaufen mit aktivem Rücklauf dieselben zehn
Prüfmuster, die im vollständigen Paartraining nie vorkamen:
die leere Menge, vier Einzelhinweise, vier Dreiergruppen
und alle vier Hinweise zusammen.

Ein Empfänger meldet seinen Hinweis, wenn sein aktueller
Potenzialzuwachs mindestens 5/8 beträgt. Ein Empfänger ohne
seinen Hinweis kann im Zielmodell höchstens 9/16 erreichen,
mit seinem Hinweis mindestens 11/16. Die feste Schwelle liegt
dazwischen. Das vollständige Paartraining mit Referenzmessung
muss in allen zehn Prüfmustern die gesamte aktive Hinweisgruppe
erkennen und jeden der 16 Zielbeiträge bis auf 0,01 treffen.
Die anderen Gruppen müssen mindestens ein Prüfmuster verfehlen.
Für die fest gekoppelten Hinweise wird zusätzlich geprüft,
dass ihre Gewichte pro Empfänger identisch bleiben.

## Lean und Folgerungen für die Lernregel

[Lean-Modul](../lean/Research/LocalDynamics/OverlapIdentification.lean).
Sind `d₁,…,d₄` die Abweichungen der vier Beiträge eines Empfängers
von den Zielbeiträgen, dann ist der quadratische Fehler über die
sechs Paare nach `pair_loss_eq` gleich

```text
Σᵢ<ⱼ (dᵢ + dⱼ)² = 2 Σᵢ dᵢ² + (Σᵢ dᵢ)².
```

Daraus folgen die eindeutige Identifikation jedes Beitrags bei
Paarfehler null und eine Schranke für den Fehler in einer beliebigen
weiteren linearen Mischung. Bei fest gekoppelten Hinweisen dagegen
ändert eine gleich große Verschiebung der Gewinne in entgegengesetzte
Richtungen keine Trainingsbeobachtung. Ein Einzelhinweis kann diese
beiden Lösungen auseinanderhalten.

Mit konstantem Rücklauf `r` auf jedem der sechs Paare lassen sich
die verunreinigten Trainingssignale exakt durch eine Verschiebung
jedes Beitrags um `r/2` darstellen. Bei einer Probe aus `k` aktiven
Hinweisen ergibt das die Abweichung `k r/2`. In diesem
Versuchsaufbau löst jedes Paar früh genug ein Relais aus, denn der
summierte Mindestbeitrag von 1/4 übertrifft selbst nach maximal
1/24 hemmendem Rest die Relaisschwelle von 1/5. Bei sechs
stillen Takten klingt das Potenzial vor dem nächsten Cue hinreichend
ab, damit das Relais wieder verfügbar ist. Das Trainingssignal im
unterbrochenen Vergleich ist der äußere Eingang allein.

Für die saubere Messung lässt sich auch die feste Lernrate
einordnen. Bezeichne `L(w)` den mittleren quadratischen Paarfehler
und `gᵢ = 1/8 + 3wᵢ/4` den Beitrag eines aktiven Hinweises. Die
mittlere E-9-Evidenz eines Kontakts entspricht der negativen
partiellen Ableitung von `L` mal `4gᵢ/3`. Der begrenzte
Gewichtsschritt hat damit die Form einer Gradientenaktualisierung
mit einer eigenen Schrittweite je Kontakt. Jede dieser Schrittweiten
liegt zwischen 0 und 7/24. Aus der oberen Schranke
`Σᵢ<ⱼ (dᵢ+dⱼ)² ≤ 6 Σᵢ dᵢ²` folgt, dass der quadratische Rest bei
einer Gewichtsänderung `δ` höchstens `9/16 · Σᵢ δᵢ²` beträgt.
Unter diesen Bedingungen hält die Aktualisierung den mittleren
Paarfehler konstant oder senkt ihn. Die genaue Fehlertoleranz
nach 4096 Fenstern wird im Versuch geprüft.

## Messung

Aufruf aus `NERVA_Math` über `python3 -B research/experiments/overlapping_cues.py`.
Ein Muster zählt nur dann als richtig, wenn die ausgegebene
Hinweisgruppe exakt stimmt. Der RMSE bezieht sich auf alle vier
Potenzialzuwächse je Prüfmuster.

| Trainingsbedingung | Prüfmuster richtig | RMSE | Größter Beitragsfehler |
| --- | ---: | ---: | ---: |
| Alle Paare, Rücklauf während der Messung unterbrochen | 10/10 | 8,66 × 10⁻⁹ | 7,11 × 10⁻⁹ |
| Alle Paare, Rücklauf während der Messung aktiv | 6/10 | 0,145 | 0,0676 |
| Stets dieselben zwei Paare | 2/10 | 0,158 | 0,250 |
| Gewichte eingefroren | 2/10 | 0,194 | 0,375 |

## Grenzen und Bezug zu NERVA

Die zwölf Neuronen trennen neue Kombinationen aus bekannten
Hinweisen in einem additiven Modell. Der Versuch setzt die
Ausleseschwelle, die erregenden und hemmenden Rollen sowie den
Zeitpunkt des externen Eingriffs voraus. Eine fehlende
Unterscheidbarkeit am Eingang lässt sich durch die Lernregel nicht
aufheben. Die Anordnung prüft keine selbstständige Wahl eines
Referenzsignals und keine Spezialisierung mehrerer Gewebe.

[H250](../../../NERVA_Modell/research/intrinsic/H250-results.md)
liefert eine Referenz für diese Beobachtungsgrenze. Zusammengefasste
Rezeptormengen unterschieden dort die zwei Antwortrollen nicht,
während ihre gemeinsame Belegung ausreichte. Der Transfer in H250
betraf neue Namen bei bekannten Kombinationen der relevanten
Merkmale. [H226](../../../NERVA_Modell/research/intrinsic/H226-results.md)
zeigt einen Zusammenfall von Textspuren an verschiedenen Orten
bei gemeinsam geführter Spur. Fünfzehn lokale Tests zu Rollen,
ortsgebundenen Spuren und Transfer bestanden anhand archivierter
Testfälle. Es gab keinen neuen Debian-Lauf.
