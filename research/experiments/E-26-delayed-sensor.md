# E-26 · Eine Lernreferenz aus dem späteren Sensorsignal

[Lean zur Messung](../lean/Research/LocalDynamics/DelayedSensor.lean) ·
[Lean zur Vorhersagbarkeit](../lean/Research/LocalDynamics/SensorRouting.lean) ·
[E-25](E-25-inhibitory-gain.md) ·
[Versuchscode](../../../NERVA_Modell/research/intrinsic/delayed_sensor.py) ·
[Tests](../../../NERVA_Modell/research/intrinsic/test_delayed_sensor.py)

## Frage und Modell

Kann ein Empfänger selbst aus einer späteren Messung ableiten, welche
frühen Beiträge er zur Vorhersage unterdrücken sollte? Wir verwenden
die Hemmregel von E-25. Beide Ausgaben erhalten zur Zeit t das
gleiche Potenzial `u = x₀ + x₁ + b B` vor der Hemmung. Die zwei
Hinweise und der Hintergrundschalter B sind binär. Gleiche
Hinweisstärken verhindern eine vorgegebene Bevorzugung.
Alle Hemmstärken starten bei null, die frühe Schwelle bei 1/2.

Zwei getrennte Versuche beginnen mit identischen Eingängen und
Zuständen. Auf dem Weg zu zwei Sensoren bleiben die Signale entweder
in ihren Spuren oder wechseln die Spuren. Erst bei t+1 sieht jede
Ausgabe die analoge Messung ihres eigenen Sensors. Der frühe
Impuls a derselben Ausgabe wirkt auf diese Messung zurück.

```text
z(t+1) = s(t+1) + λ a(t) + e(t+1)      |e| ≤ ε
```

Der Umweltsimulator kennt die Zuordnung und den ungestörten
Sensorwert s aus {0,1}. Die Lernregel erhält den frühen lokalen
Zustand, das Ankunftsmuster, a und z. Sie kennt die Sensorgrenze
1/2 und die Fehlerschranke ε. Die tatsächliche Rückwirkung λ bleibt
ihr verborgen. Die Zuordnung einer Ausgabe zu ihrem Sensor und die
Verzögerung um einen Takt sind vorgegeben.

## Eigenrückwirkung und Unsicherheit

Wie in [E-21](E-21-external-validation.md) variieren wir die Handlung
bei festgehaltenem Außenreiz. Zwei separate Messpaare je Sensor
entstehen bei erzwungener Ruhe und erzwungenem Impuls, einmal bei
jedem Sensorgrundwert. Die Differenz d enthält den Fehler beider
Messungen. Daher liegt λ im Schnitt [L,H] der beiden Intervalle
`[d − 2ε, d + 2ε]`. Aus z ergibt sich

```text
z − a H − ε  ≤  s  ≤  z − a L + ε.
```

Liegt das ganze Intervall ab 1/2, entsteht die Referenz 1. Liegt
es ganz unter 1/2, entsteht die Referenz 0. Bei Überschneidung,
fehlender Messung oder ungültiger Kalibrierung entfällt die Probe.
Ein gültiges Intervall hat höchstens die Breite `6ε`. Ist diese
kleiner als 1/2, ist für die beiden möglichen Werte von s immer
eine Entscheidung möglich. Wir verwenden `ε = 1/16` wie bei den
Störungen in E-25. Die Rückwirkungen 3/4 und 7/8 überschreiten auch
bei maximalem Messfehler allein die Sensorgrenze.

## Versuchsaufbau und vorab festgelegte Kriterien

Die drei Serien aus E-25 verwenden `b = 5/4` und `5/4 ± 1/16`.
Bei B = 0 und B = 1 durchlaufen die vier Hinweismuster jeweils
eine Folge von 16 Übergängen. Jedes geordnete Paar aus vorherigem
und aktuellem Muster kommt einmal vor. Ein vorangestelltes Muster
liefert die erste Vorgeschichte. Jede Ausgabe erhält so 96 gewertete
Messungen. Während der Aufnahme bleiben die frühen Gewichte fest.

Die drei Serien liefern zunächst einen Vorschlag nach E-25.
Die Schwelle liegt in der Mitte der Klassenextrema der Nennserie.
Wir übernehmen Gewichte und Schwelle gemeinsam, wenn beide Klassen
in jeder Serie belegt sind und dieselbe Schwelle sie in allen drei
Serien mit positivem Abstand trennt. Andernfalls bleibt der
Ausgangszustand erhalten. Eine Vergrößerung der Lücke allein
kann selbst bei unvorhersagbaren Referenzen gelingen.

1. Mit korrigierter Messung sollen alle 192 Referenzen je Umgebung
   mit einer Wiederholung bei abgeschalteter Rückwirkung übereinstimmen.
   Beide müssen dieselben Stärken und Schwellen ergeben.
2. Für den Test bleiben die frühen Vorhersagen eingefroren.
   Der Vergleich erfolgt mit den späteren Sensoren bei erzwungener
   Ruhe. Die 48 Fälle kombinieren die vier Hinweismuster mit Hintergrund
   null oder `5/4 ± 1/8` und unabhängig um `±1/16` veränderten
   Hinweisstärken. Beide Umgebungen sollen jeweils 48/48 mit einem
   Mindestabstand von 1/4 erreichen. Beim Wechsel in die andere
   Umgebung ohne erneutes Lernen erwarten wir 24/48.
3. Die rohe, direkt bei 1/2 ausgewertete Messung soll denselben
   Lernverlauf ergeben wie die Bestätigung durch den eigenen Impuls.
   Beide sollen bei einzeln aktiven Hinweisen scheitern.
4. Bei Zuordnung der korrigierten Messung des vorherigen Musters
   darf keine neue Verschaltung freigegeben werden. Bei unterbrochenem
   äußeren Weg sollen positive Referenzen ausbleiben. Widersprechen
   sich die Kalibrierpaare, sollen beide Klassen ausbleiben.
5. Für jede identische frühe Vorhersage prüfen wir beide möglichen
   späteren Wege. Bei genau einem aktiven Hinweis unterscheiden
   sich die beiden späteren Sensormuster. Daraus folgt eine Obergrenze
   von 6/8 über die vier Muster und beide Wege.

## Zusatzprobe nach dem ersten Lauf

Nach dem Erwerb der geraden Zuordnung wechseln die beiden Spuren.
Die bisherige Vorhersage bestimmt jetzt den Impuls a und somit die
Rückwirkung auf die neue Messung. Anschließend kehren die Spuren
zur ursprünglichen Zuordnung zurück.

Hier gibt es eine Grenze der Viergruppenregel von E-25. Der früher
unterdrückte Hinweis ist nach dem Wechsel genau derjenige, den das
Neuron vorhersagen soll. Sein Ankunftsbit x stimmt dann immer mit
der korrigierten Referenz y überein. Zwei der vier Gruppen fehlen.
Wir erwarten, dass die unveränderte Prüfung den alten Kontakt
beibehält und nur 24/48 Testfälle gelingen.

In einer zweiten Auswertung derselben Aufnahme prüfen wir einen
bereits wirksamen Hemmweg auch dann auf Rücknahme, wenn in jeder
der drei Serien beide Klassen vorliegen und **jede** Beobachtung
`x = y` erfüllt. Aus den vorhandenen Extrema folgt in diesem Fall

```text
D(g) = (p₁ − g) − n₀,    D(0) − D(g) = g.
```

Jede positive Stärke verschlechtert hier die gemessene Trennung.
Wir setzen diese Stärke im Vorschlag auf null und bewerten die
übrigen Wege erneut. Die gemeinsame Prüfung vor der Übernahme
bleibt bestehen. So sollen nach Wechsel und Rückkehr jeweils
48/48 gelingen. Eine einzelne abweichende Serie und vollständiger
Ausfall der äußeren Signale sollen den gelernten Zustand erhalten.

## Messwerte

Die Kalibrierung ergab für Sensor 0 das Intervall [12/16, 15/16]
und für Sensor 1 [11/16, 14/16]. Die tatsächliche Rückwirkung lag
jeweils am Rand. Die Messfehler wechselten im Training zwischen
−1/16 und +1/16. Für die ungültige Kalibrierung stieg die
Rückwirkung beim zweiten Messpaar um 1/2.

Die Tabelle gilt für **jede** der beiden getrennt gelernten Umgebungen.
Jeder Test zählt eine Ausgabe nur bei zwei korrekten Bits. Alle
Testläufe verwenden den intakten äußeren Weg.

| Lernreferenz | Positive / gültige Messungen | Alle Muster | Genau ein Hinweis aktiv |
|---|---:|---:|---:|
| Korrigierter Sensor | 96/192 | 48/48 | 24/24 |
| Rückwirkung abgeschaltet | 96/192 | 48/48 | 24/24 |
| Roher Sensor | 168/192 | 16/48 | 0/24 |
| Eigener früher Impuls | 168/192 | 16/48 | 0/24 |
| Korrigierter Sensor des vorigen Musters | 96/192 | 16/48 | 0/24 |
| Äußerer Weg beim Lernen unterbrochen | 0/192 | 16/48 | 0/24 |
| Widersprüchliche Kalibrierung | keine gültige Messung | 16/48 | 0/24 |

Alle korrigierten Referenzen stimmten einzeln mit der Wiederholung
ohne Rückwirkung überein. Beide Ausgaben lernten die Hintergrundhemmung
5/4 und die Schwelle 1/2. Auf der geraden Strecke hemmte Ausgabe 0
den Hinweis 1 mit Stärke 1 und Ausgabe 1 den Hinweis 0. Auf der
gekreuzten Strecke vertauschten sich diese Wege. Der kleinste
Testabstand betrug jeweils 1/4.

Die rohe Messung bestätigte in jedem Fall den eigenen Impuls. Obwohl
die anfängliche Verschaltung ihre so gewonnenen Klassen mit Abstand
1/2 trennte, verfehlte sie alle Einzelhinweise. Die zeitversetzte
Kontrolle hatte gleich viele positive Messungen wie die korrigierte
Variante. Sie schlug die vollständige Hemmung aller drei Eingänge
vor. Damit wäre die Lücke in der Nennserie null und der kleinste
Abstand über alle Serien −1/16. Die Übernahmeprüfung erhielt den
Ausgangszustand.

| Wechsel der gelernten Strecke | Korrekte Vorhersagen |
|---|---:|
| Gerade gelernt, gekreuzt geprüft, Zustand eingefroren | 24/48 |
| Gekreuzt neu vermessen, ausschließlich Viergruppenregel | 24/48 |
| Dieselben Messungen mit Prüfung der alten Hemmung bei x = y | 48/48 |
| Zurück zur geraden Strecke und erneut gelernt | 48/48 |

Nach der Rückkehr waren Stärken und Schwellen exakt wiederhergestellt.
Bei einer abweichenden Serie von drei und bei fehlendem äußeren Reiz
blieb der vorhandene Zustand erhalten. Die Zusatzprobe setzt die
Stärke eines störenden Kontakts auf null. Der Kandidat bleibt verfügbar.

## Was ist bewiesen?

- In `DelayedSensor` beweisen `calibration_contains`,
  `intersect_calibrations_contains` und `intersect_calibrations_width`
  die Schranken der Kalibrierung. `reading_sound` und `reading_complete`
  begründen die Klassifikation bei gültiger Fehlerschranke und
  konstanter additiver Rückwirkung.
- In `SensorRouting` zeigt `identical_histories_bound`, dass bei
  identischem frühem Verlauf über beide möglichen Wege höchstens
  6/8 gelingen. `upper_bound_attained` zeigt die Erreichbarkeit.
  Ein eingefrorener gelernter Zustand erzielte 48 Treffer auf seiner
  Strecke und 24 auf der anderen, also genau 72/96. Getrenntes
  Lernen liefert unterschiedliche Vorgeschichten.
- `aligned_inhibition_extrema` und `aligned_removal_improves_gap`
  begründen die Rücknahme bei vollständiger Übereinstimmung in den
  beobachteten Fällen. `coincident_potentials_no_threshold` schließt
  eine Trennung gleicher Potenziale mit gegensätzlichen Referenzen aus.

## Grenzen

Die Lernregel bekommt keinen Sollimpuls pro Versuch. Das Vorhersageziel
ist durch Sensor, Messzeit und feste Pegel vorgegeben. Die Kalibrierung
setzt wiederholbare Außenreize und einen Eingriff in die eigene Ausgabe
voraus. Eine unbemerkte Änderung der Rückwirkung nach der Kalibrierung
kann die Korrektur verfälschen. Der Versuch prüft zwei getrennte
Rückwege und festgehaltene Messserien im reduzierten Modell.
Er belegt keine allgemeine Identifizierbarkeit bei gekoppelten
Sensoren oder fortlaufend veränderlicher Umgebung.

Aufruf aus `NERVA_Modell/research` mit einem freien Ausgabepfad.

```bash
python3 -B -m unittest -v intrinsic.test_delayed_sensor intrinsic.test_inhibitory_gain
python3 -B -m intrinsic.delayed_sensor /tmp/nerva-e26.json
```
