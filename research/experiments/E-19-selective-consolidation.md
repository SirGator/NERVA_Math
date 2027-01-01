# E-19 · Selektive Konsolidierung

[E-18](E-18-h275-prediction-channel.md) ·
[Versuchscode](../../../NERVA_Modell/research/intrinsic/h275_consolidation.py)

Der getrennte Vorhersagekoeffizient aus E-18 erhält einen kurzen
vorzeichenbehafteten Zähler. Drei aufeinanderfolgende Messfenster
mit gleichgerichteter Evidenz geben die Aktualisierung nach E-9 frei.
Ein Vorzeichenwechsel startet bei eins in neuer Richtung. Fehlende
oder neutrale Evidenz beendet die Bestätigung und lässt den
gespeicherten Vorhersagewert unverändert. Drei ist die kleinste
Bestätigungszahl, die hier zwei aufeinanderfolgende Ausreißer
unterdrückt. Die native Leitstärke dient weiterhin als feste
Übertragungsgröße.

Im skalaren Versuch bleiben ein und zwei gegensätzliche Proben,
abwechselnde Evidenz und isolierte Proben zwischen Leerfenstern
ohne Änderung des gespeicherten Werts. Die dritte Gegenprobe
erlaubt eine Anpassung. Bei dauerhaft geändertem Signal muss der
neue Sollwert bis auf 0,001 erreicht werden. Nach erneuter
Richtungsumkehr muss der alte Sollwert wieder erreichbar sein.

Im H275-Nachlauf prüfen wir dieselben markierten Daten wie E-17.
Abschnitte 5 und 6 liefern Training, Abschnitt 7 bleibt für die
Prüfung zurückgehalten. Der Vergleich verwendet 10 und 20 ms,
dieselbe Kontaktselektion und dieselben Gewichtsgrenzen. Als
Messfenster dienen die bisherigen 32 Takte. Fehlende Fenster
unterbrechen die Bestätigung, auch am Übergang zwischen den
Abschnitten. Wir messen Fehler, tatsächlich geänderte Kontakte
und freigegebene Fenster gegenüber der sofortigen E-9-Aktualisierung.

## Ergebnis

[Lean](../lean/Research/LocalDynamics/Consolidation.lean) bestätigt die
Gewichtsschranke, die Neutralität bei fehlender oder ausgeglichener
Evidenz und die ersten drei Schritte nach einer Richtungsumkehr.

Ein einzelner Ausreißer änderte den sofort aktualisierten Koeffizienten
von 0,75 auf 0,609375. Mit Bestätigung blieb der gespeicherte Wert
nach einem und zwei Ausreißern exakt 0,75. Die dritte Gegenprobe
erlaubte den ersten Schritt auf 0,609375. Die dauerhafte Umkehr
führte den Koeffizienten auf 0,25. Nach 65.536 Leerfenstern war
er unverändert. Die erneute Umkehr führte auf 0,75 zurück.
Abwechselnde Evidenz und isolierte Proben zwischen Leerfenstern
änderten den gespeicherten Wert im Versuch nicht.

| Abstand | Kontakte mit Änderung | Fenster mit Änderung | Prüf-MSE eingefroren | sofort | konsolidiert |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10 ms | 49 / 215 | 83 / 1821 | 2,90445 | 2,65300 | 2,85134 |
| 20 ms | 63 / 213 | 122 / 1862 | 2,78668 | 2,52025 | 2,71451 |

Die Bestätigung schützt im Modell vor kurzen Abweichungen,
unterbricht aber auf der lückenhaften H275-Spur viele Lernfolgen.
Eine bereits gebildete Kandidatenspur über Leerfenster hinweg
altern zu lassen ist eine andere Hypothese. Sie ist hier ungeprüft.
Die Archivzahlen messen ausschließlich den Vorhersagefehler
auf derselben festgehaltenen Spur.

Aufruf aus `NERVA_Modell/research`.

```bash
python3 -B -m intrinsic.h275_consolidation ../../.nerva-runs/e16-h275-copy-stratum /tmp/nerva-e19.json
```
