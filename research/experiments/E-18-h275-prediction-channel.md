# E-18 · Vorhersage und Übertragung getrennt

[E-17](E-17-h275-shadow-learning.md) ·
[Auswertung](../../../NERVA_Modell/research/intrinsic/h275_prediction_channel.py)

## Modell und Gegenrechnung

Ein Kontakt trägt den signierten Beitrag `s a g` zur Membran
bei. `s` ist die Polarität, `a` das Ankunftssignal und `g`
die Leitstärke. Ein separat gespeicherter Informationskoeffizient
`k` liefert die Korrektur `s a (k − g)` für einen eigenen
Vorhersagewert. Die E-17-Regel aktualisiert `k`.
Die Membrangleichung bleibt von `k` unabhängig. Bei gleichem
Anfangszustand und gleichen Eingängen folgt durch Induktion über
die Takte dieselbe Membran- und Spiketrajektorie, solange der
Vorhersagewert nicht in die Eingänge oder Schwellen zurückwirkt.

Wir übernehmen die in E-17 auf den Durchgängen 5 und 6
gelernten markierten Koeffizienten. In Durchgang 7 setzen wir
sie für alle gewerteten Kontakte eines Ziels gemeinsam in
den Vorhersagewert ein. Der mittlere quadratische Fehler zählt
jede verfügbare Ziel-Zeit-Probe einmal. Die Schwellenprüfung
nutzt alle betroffenen Integrationen des gespeicherten
Durchgangs und vergleicht dieselben Koeffizienten als direkte
Leitstärken oder als getrennte Vorhersage.

| Abstand | Ziel-Zeit-Proben | MSE bisher | MSE Vorhersage | Schwellenwechsel direkt | Schwellenwechsel getrennt |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10 ms | 1427 | 2,73470 | 2,51614 | 3816 / 10040 | 0 / 10040 |
| 20 ms | 1403 | 2,77044 | 2,53126 | 4027 / 9999 | 0 / 9999 |

Die Null bei den Schwellenwechseln folgt aus der Trennung. Der
zusätzliche Befund ist der verringerte Vorhersagefehler beim
gemeinsamen Einsatz der gelernten Koeffizienten. Die
Gegenrechnung lässt die archivierte Spur fest. Sie prüft
keine Nutzung des Vorhersagewerts für eine eigenständige
Netzentscheidung und keinen Ersatz für STDP.

## Prüfkriterien für die weiteren Eigenschaften

| Eigenschaft | Kleinster zu prüfender Mechanismus | Vergleich |
| --- | --- | --- |
| Selektive Konsolidierung | Eine schnelle Spur und ein langsamer Koeffizient, dessen Fortschreibung wiederholte gerichtete Evidenz erfordert | Einzelner Ausreißer, wiederholte Umkehr, Wiederabruf nach Ruhe |
| Interne und externe Aktivität | Vergleich einer Vorhersage mit einer unabhängig variierten äußeren Beobachtung | Reiz bei gleicher Handlung variieren, Handlung bei gleichem Reiz variieren; fehlende Beobachtung aussetzen |
| Funktionale Erregung und Hemmung | Kurzzeitiger Eingriff in einen Kontaktwert bei gleicher beobachteter Vorgeschichte | Aufgabenfehler und Unterscheidbarkeit von Mustern messen; Aktivitätsmenge gesondert vergleichen |
| Strukturelle Entwicklung | Lokale Bestätigung für Aufbau und nachgewiesene Entbehrlichkeit für Rückbau; Ruhe ohne Verlernprobe | Seltene, später wieder benötigte Verbindung gegen wiederholt entbehrliche Verbindung prüfen |

Vom gemeinsamen Projektordner aus.

```bash
cd NERVA_Modell/research
python3 -B -m intrinsic.h275_prediction_channel ../../.nerva-runs/e16-h275-copy-stratum /tmp/nerva-e18.json
```
