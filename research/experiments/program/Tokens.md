# E-39 · Bereich E · Kontext, fehlende Rückmeldung und Umkehr

[Versuch](../../../../Nerva_Tokens/examples/active_information/retention.rs) ·
[Auswertung](tokens.py) · [Vorversuch E-34](../E-34-balanced-context.md)

## Fragen und Vergleich

1. Hilft ein gemeinsamer Vergleich zweier Zielzuordnungen beim
   anschließenden Entscheiden aus **einem** Präfix?
2. Was bleibt nach einer Phase ohne Rückmeldung, einer widersprüchlichen
   Rückmeldung oder einer Umkehr der Zuordnung erhalten?
3. Als nachträgliche Übertragung der Idee aus E-37 prüfen wir, ob sich
   der gemeinsame Hintergrund der Ausgaben vor der Entscheidung
   abziehen lässt. Die Kalibrierung läuft außerhalb des Netzes. Es
   wurden keine Synapsengewichte aus Sensory übertragen.

Wir verwenden das direkte `NeuralTokenModel` aus E-34 mit 128 Zellen,
512 Kanten, 47 Zeichen und den Seeds 113, 157 und 211. Die CPU-Läufe
nutzen die in E-34 festgelegten Git-Objekte. Das Programm baut sie in
einem temporären Verzeichnis auf. Laufende Änderungen an den beiden
Bibliotheken gehen dadurch nicht in den Vergleich ein.

Jeder Füller umfasst fünf Zeichen aus c bis w. Danach folgt `ab?` oder
`ba?`. Häufigkeiten und letztes Zeichen stimmen überein. In einer Welt
folgt x auf die erste und y auf die zweite Reihenfolge. In der zweiten
Welt sind die Ziele vertauscht. Ein Trainingsschritt verwendet jedes
Präfix zweimal und jedes Ziel zweimal. Im Nullversuch erhält jedes
Präfix beide Ziele. Der Füller-Seed ist 3901. Erwerb, Umkehr und
Wiedererwerb verwenden je 96 verschiedene Füller. Zwei davon getrennte
Testfelder umfassen je 64 weitere Füller. Die Auswertung setzt den
kurzfristigen Zustand vor jedem Präfix zurück.

* **Standard** optimiert die letzte Vorhersage jeder der vier Folgen.
* **Kontrast** ergänzt im gleichen Modell pro Schritt zwei
  Vergleiche der richtigen mit der vertauschten Zuordnung, jeweils
  mit Gewicht 2 und Temperatur 1. Beide Anteile haben die gleiche
  Gesamtgewichtung. Zusätzliche Rechenarbeit fällt beim Training an.

Nach 32 und 384 Trainingszielen wird gemessen. Aus demselben
Trainingsstand nach 384 Zielen gehen drei getrennte Zweige hervor.

| Zweig | Ablauf |
|---|---|
| Keine Rückmeldung | Inferenz über 384 Präfixe ohne Lernschritt |
| Neutrale Rückmeldung | Dieselben Präfixe mit je beiden Zielen, 384 Trainingsziele |
| Umkehr und Rückkehr | Erster gegensätzlicher Viererblock, dann insgesamt 384 umgekehrte Ziele, anschließend 384 Ziele mit der ursprünglichen Zuordnung |

Die Phase ohne Rückmeldung prüft die Stabilität der Inferenz. Sie
enthält weder einen expliziten Zeitzerfall noch konkurrierendes Lernen.
Eine neutrale Rückmeldung enthält dagegen echte Lernschritte. Der
Nullversuch beginnt bei der Initialisierung. Der neutrale Zweig beginnt
nach dem Erwerb.

## Auswertung

Ein Fall besteht aus einem Füller und einem Modellseed. Er zählt erst
bei Erfolg für **beide** Zuordnungen. Gleichstände gelten als Fehler.
Die Auswertung orientiert die Entscheidung zum Zeitpunkt der Umkehr
auf die neue Zuordnung, sonst auf die ursprüngliche. Die zusätzlich
gespeicherten Kennzahlen `original_nll`, `original_hits_47` und
`original_mean_margin` behalten stets die ursprüngliche Orientierung.

Für zwei Präfixe seien a und b die Differenzen zwischen dem Logit
ihres jeweiligen ursprünglichen Ziels und dem des anderen Ziels.

* **Einzelentscheidung** verlangt a > 0 und b > 0. Das ist die primäre
  bedingte Erstwahl zwischen x und y wie in E-34.
* **Kalibriert** verlangt a − c > 0 und b + c > 0. c ist der Mittelwert
  der Logitdifferenz x gegen y über die beiden Präfixe der ersten acht
  Trainingsfüller am aktuellen Messpunkt. In der umgekehrten Welt
  wechselt das Vorzeichen von c mit der Orientierung. Ein fester
  Wert gilt für alle Prüffüller eines Modells und Messpunkts.
* **Gemeinsame Zuordnung** verlangt nur a + b > 0. Dafür müssen beide
  Testpräfixe gleichzeitig verfügbar sein. Das ist eine ergänzende
  Auswertung des Ordnungssignals.

Bei der Umkehr gelten jeweils die umgekehrten Ungleichungen. Die
Kalibrierung wurde nach der ersten Auswertung ergänzt. Für die Tabelle
nutzen wir ausschließlich das zweite, bis dahin unbenutzte Testfeld
mit 192 Fällen. Es prüft neue Füller bei denselben drei Modellstarts.

| Phase | Einzelentscheidung Standard / Kontrast | Kalibriert Standard / Kontrast | Gemeinsame Zuordnung Standard / Kontrast |
|---|---:|---:|---:|
| Nullversuch | 0 / 0 | 0 / 0 | 0 / 0 |
| Nach 32 Zielen | 0 / 0 | 0 / 0 | 0 / 0 |
| Nach 384 Zielen | 0 / 0 | 2 / 3 | 39 / 50 |
| Ohne Rückmeldung | 0 / 0 | 2 / 3 | 39 / 50 |
| Neutral | 0 / 0 | 4 / 1 | 32 / 45 |
| Nach einem gegensätzlichen Viererblock | 0 / 0 | 1 / 3 | 33 / 61 |
| Umgekehrt | 0 / 0 | 0 / 1 | 28 / 27 |
| Wiedererwerb | 0 / 0 | 2 / 2 | 45 / 35 |

**Keine der beiden Lernregeln besteht die primäre Kontextaufgabe.**
Bei den 47 möglichen Ausgaben gelangen nach 384 Zielen in beiden
Armen 384 von 768 richtigen Erstwahlen, ebenso im Nullversuch.
Die stabilen Ausgaben während der reinen Inferenz belegen daher
noch kein funktionales Kontextgedächtnis. Die gemeinsame Zuordnung
stieg beim Erwerb im ersten Testfeld von 32 auf 60 und im zweiten von
39 auf 50. Im zweiten Feld lauteten die drei Seed-Ergebnisse 7, 21, 11
gegenüber 22, 10, 18. Bei der Umkehr war kein vergleichbarer Vorteil
zu sehen. Der globale Abzug eines Hintergrundwertes reicht in
diesem Versuch nicht für eine zuverlässige Einzelentscheidung.

## Reproduktion

```bash
python3 -B NERVA_Math/research/experiments/program/tokens.py --out .nerva-runs/e39-program/track-e.json --raw .nerva-runs/e39-program/track-e.tsv
python3 -B NERVA_Math/research/experiments/program/test_tokens.py
```

Die JSON-Zusammenfassung bezieht sich auf das zweite Testfeld. Die
Messreihen enthalten beide Felder mit Auswertung je Seed. Zwei
getrennte Builds lieferten dieselben 13.824 Datenzeilen. Die
Rohdatei ist optional. Der Rust-Test prüft die Eindeutigkeit aller
Füller, die gleiche Endmarke und die Häufigkeiten in den Batches.
