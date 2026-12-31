# E-17 · Vorhersage im festen H275-Nachlauf

[Messdatenbasis E-16](E-16-h275-telemetry.md) ·
[Auswertung](../../../NERVA_Modell/research/intrinsic/h275_evidence_learning.py)

## Vorab festgelegtes Verfahren

Die aktive Lernregel wird im Nachlauf getrennt von der
Netzdynamik ausgewertet. Für jeden Kontakt wird eine eigene
Gewichtsänderung berechnet. Dabei bleiben alle anderen
Eingänge und alle aufgezeichneten Ereignisse fest. Dieses
Verfahren liefert eine bedingte Gegenrechnung für einen
einzelnen Beitrag. Der gemeinsam auftretende Effekt
mehrerer geänderter Gewichte wird damit nicht simuliert.

Die archivierten Abschnitte 5 und 6 liefern die Trainingsdaten.
Abschnitt 7 bleibt bis zur Auswertung unbenutzt. Die
Hauptprüfung verwendet den Abstand von 10 ms. Der gleiche
Vergleich bei 20 ms ist eine gesondert berichtete Kontrolle.
Einbegriffen sind nichtrefraktäre Ankünfte mit einer markierten
visuellen Ankunft am selben Ziel im vorgesehenen Folgetakt.
Je Kontakt werden mindestens vier Trainingsproben und zwei
Prüfproben verlangt. Gezählte Proben mehrerer Kontakte können
dasselbe visuelle Ereignis betreffen.

Der Prädiktor ist affine lokale Eingangssumme `b + s g`. Das
Vorzeichen `s` bleibt durch die Quelle bestimmt. `b` entsteht
durch Abzug der archivierten Kontaktamplitude von der
archivierten Eingangssumme. `g` startet beim archivierten
Betrag und liegt innerhalb der nativen Grenzen [0, 2].
Die E-9-Regel aktualisiert einmal pro 32-Takt-Fenster nach
Mittelung der in diesem Fenster fälligen Evidenzwerte.
Die Lernrate ist 1/4. Die Lernarme bewerten die offline
gepaarten Proben eines Fensters mit demselben Gewicht.
Bei fehlenden Proben wird kein Gewichtsschritt ausgeführt.

- **Markiert:** Referenz ist der visuelle Beitrag des
  späteren Takts, wie in E-16.
- **Gesamt:** Bei denselben Proben ist die Referenz die
  gesamte spätere Eingangssumme. Verfügbarkeit und Lernrate
  sind gleich wie im markierten Arm.
- **Zeitlich vertauscht:** Die visuellen Referenzwerte werden
  je Ziel und Trainingsabschnitt um eine halbe Liste der
  beobachteten Probezeitpunkte zyklisch verschoben. Alle
  Kontakte an einem Ziel im selben Takt sehen denselben
  vertauschten Wert. Zahl und Verteilung der Referenzwerte
  je Ziel und Abschnitt bleiben erhalten.
- **Eingefroren:** Die Vorhersage verwendet das alte Gewicht.
- **Quadratischer Fit:** Der auf [0, 2] begrenzte Mittelwert
  der aus den Trainingsproben einzeln abgeleiteten Gewichte
  minimiert den Trainingsfehler für genau diesen Kontakt.
  Diese Kontrolle trennt die gegebene Datenlage vom
  schrittweisen E-9-Verfahren.
- **Zielmittel:** Eine einfache Vergleichsvorhersage nutzt
  nur den mittleren visuellen Referenzwert je Ziel aus den
  markierten Trainingsproben. Wiederholte Ankünfte zum
  selben Probezeitpunkt zählen dafür einmal.

Alle Prüfverluste verwenden die ursprünglichen, markierten
Referenzwerte aus Abschnitt 7. Hauptmessgröße ist der mittlere
quadratische Fehler je verwertbarer Kontaktprobe. Zusätzlich
werden Trefferzahlen je Ziel, die beiden Stichproben und
die Zahl der tatsächlich veränderten Referenzwerte im
Zeitvergleich berichtet. Ein Vorteil der markierten Regel
setzt geringeren Prüffehler als im eingefrorenen Arm und
im Gesamtarm voraus. Ein Hinweis auf zeitliche Zuordnung
verlangt darüber hinaus geringeren Fehler als nach
Vertauschung und beim Zielmittel.

## Ergänzende Schwellenprüfung

Nach der Einzelkontaktmessung setzen wir die gelernten
Gewichte für alle gewerteten Kontakte zugleich in die
archivierten Eingangssummen des Prüfblocks ein. Hier zählen
auch Takte mit rekurrenter Ankunft ohne spätere visuelle
Referenz. Ankünfte, Membranwerte vor dem Takt, Schwellen
und Refraktärzeiten werden aus der Aufzeichnung übernommen.
Gemessen wird nur, wie oft die Integration mit der
ersetzten Eingangssumme anders über einen Impuls
entscheiden würde. Die Gegenrechnung führt die veränderten
Entscheidungen in keinen späteren Takt zurück.

## Lean und Messung

[Formalisierung](../lean/Research/LocalDynamics/FixedTraceLearning.lean).
Bei festem Hintergrund und festem Vorzeichen lässt sich jede
Probe auf ein implizites Gewicht `s · (Referenz − Hintergrund)`
zurückführen. Der quadratische Verlust zerfällt in dessen
Streuung und den Fehler des gewählten Gewichts gegenüber
dem Mittel. `clipped_mean_minimizes` beweist, dass das auf
den nativen Bereich begrenzte Mittel den Verlust minimiert.
`step_batch_loss` beweist, dass der E-9-Schritt mit Lernrate
1/4 den Fehler in seinem eigenen festen Fenster nicht erhöht.
Die Aussage bezieht sich auf das Fenster des Updates.

| Verfahren | Prüf-MSE bei 10 ms | Prüf-MSE bei 20 ms |
| --- | ---: | ---: |
| Eingefroren | 2,90445 | 2,78668 |
| Markiert | 2,65300 | 2,52025 |
| Gesamt | 2,67281 | 2,54915 |
| Zeitlich vertauscht | 2,83185 | 2,70219 |
| Quadratischer Fit | 2,63482 | 2,45057 |
| Zielmittel | 3,28546 | 3,21289 |

Bei 10 ms wurden 1624 von 1744 verfügbaren Kontaktproben
aus 215 Kontakten und 89 Zielzellen gewertet. Sie entsprachen
1427 verschiedenen Kombinationen aus Ziel und Probentakt.
Die markierte Regel senkte den Prüffehler gegenüber
eingefrorenen Gewichten um 8,66 % und gegenüber der gesamten
Eingangssumme um 0,74 %. Sie war in der festgelegten Auswertung
auch genauer als die vertauschte Referenz und das Zielmittel.
Die Vertauschung änderte 904 von 2837 visuellen Beträgen in
den Ziel-Takt-Gruppen des Trainings. Gegenüber der
Gesamtsumme verbesserte die markierte Regel den mittleren
Fehler an 49 von 89 Zielen, verschlechterte ihn an 38 und
ließ ihn an zwei gleich. Die 20-ms-Auswertung ergab dieselbe
Rangfolge der sechs Verfahren bei 1590 Kontaktproben.
Die Rangfolge beschreibt einen einzelnen zurückgehaltenen
Durchgang, keine unabhängigen Wiederholungen.

### Schwellenprüfung

Mit den gemeinsam eingesetzten markiert gelernten Gewichten
war die lokale Schwellenentscheidung in der 10-ms-Auswertung
bei 3816 von 10.040 geprüften Integrationen anders. Davon
waren 3813 zusätzliche und drei entfallende Impulsentscheidungen
bei festgehaltenen archivierten Eingangssignalen. Die
eingefrorene Kontrolle reproduzierte alle Entscheidungen
in diesem Ausschnitt. Die 20-ms-Auswertung ergab 4027 von 9999
abweichende Entscheidungen. Die erste Abweichung lag in
beiden Varianten schon im ersten Takt des Prüfblocks.
Für diese Rechnung wird die exakte native Summierung in
positiven und negativen Anteilen nachgebildet. Der
Einzelkontaktfehler verwendet dagegen den affinen
Prädiktor mit der archivierten Summe als Ausgangswert.

Der Befund trennt zwei Fragen. Der verzögerte visuelle
Betrag lässt sich auf der festen Spur genauer vorhersagen.
Die dafür gelernten Gewichte greifen zugleich stark in
die lokale Schwellenentscheidung ein. Die Rechnung
rekonstruiert keine nachfolgenden Spikes oder
Desktop-Handlungen nach so einer Abweichung.

## Reproduktion

Vom gemeinsamen Projektordner aus.

```bash
cd NERVA_Modell/research
python3 -B -m intrinsic.h275_evidence_learning ../../.nerva-runs/e16-h275-copy-stratum /tmp/nerva-e17.json
```
