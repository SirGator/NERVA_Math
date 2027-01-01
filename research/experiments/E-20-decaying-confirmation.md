# E-20 · Abklingende Bestätigung

[E-19](E-19-selective-consolidation.md) ·
[Versuchscode](../../../NERVA_Modell/research/intrinsic/h275_decaying_confirmation.py)

Die Leitstärke folgt weiter E-18. Für den getrennten
Vorhersagekoeffizienten erhält der Bestätigungszähler
zwei Einheiten je gleichgerichteter Beobachtung. Ein
neutrales oder leeres Fenster zieht eine Einheit vom
Betrag ab. Ein Vorzeichenwechsel startet bei zwei in
der neuen Richtung. Der Zähler ist auf fünf begrenzt.
Die E-9-Aktualisierung erfolgt nur bei vorliegender
gerichteter Evidenz und fünf Einheiten.

Die Zahlen ergeben sich aus der Anforderung, zwei
Beobachtungen sicher zu blockieren und drei Beobachtungen
mit einem Leerfenster dazwischen zuzulassen. Zwei Stimmen
ergeben vier Einheiten. Drei Stimmen abzüglich einer
fehlenden Messung ergeben fünf. Auf einer Grenze zwischen
archivierten Durchgängen wird die kurzfristige Bestätigung
gelöscht.

Die skalare Kontrolle verwendet die Reizfolge aus E-19
sowie die Folgen Gegenprobe, Gegenprobe, Pause, Gegenprobe
und Gegenprobe, Gegenprobe, Pause, Pause, Gegenprobe.
Nur die erste darf den gespeicherten Koeffizienten bereits
bei der dritten Gegenprobe ändern. Längere Ruhe darf
ausschließlich die Bestätigung abbauen. Die Archivprüfung
nutzt unverändert die Kontakte, Lernrate, Zeitabstände und
Prüfproben von E-19. Ein nützlicher Kompromiss muss den
Ausreißerschutz im skalaren Versuch erfüllen und den
Prüffehler gegenüber strenger Bestätigung senken.

## Ergebnis

[Lean](../lean/Research/LocalDynamics/LeakyConsolidation.lean) bestätigt
die Gewichtsschranken. Nach einem Neustart des Zählers reichen zwei
gerichtete Beobachtungen auch mit dazwischenliegenden Leerfenstern
für keine Änderung. Drei gleichgerichtete Beobachtungen mit genau
einer Messlücke geben die Aktualisierung frei.

Der gespeicherte Wert blieb bei 0,75 nach den ersten zwei
Gegenbeobachtungen. Die dritte Gegenbeobachtung änderte ihn
bei einem ausgelassenen Fenster auf 0,609375. Bei zwei
ausgelassenen Fenstern blieb er bei 0,75. Ruhe löschte den
Zähler ohne Änderung des gespeicherten Werts. Dauerhafte
Umkehr und erneuter Erwerb erreichten 0,25 bzw. 0,75.

| Abstand | Streng: Fenster mit Änderung | Abklingend: Fenster mit Änderung | MSE streng | MSE abklingend | MSE sofort |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10 ms | 83 / 1821 | 266 / 1821 | 2,85134 | 2,77658 | 2,65300 |
| 20 ms | 122 / 1862 | 298 / 1862 | 2,71451 | 2,64333 | 2,52025 |

Bei 10 ms änderten sich 97 statt 49 von 215 Kontakten.
Bei 20 ms waren es 103 statt 63 von 213. Die abklingende
Bestätigung verbessert den beobachteten Kompromiss auf der
festen Archivspur. Die sofortige Aktualisierung bleibt bei
dieser Vorhersagemessung genauer. Der skalare Ausreißertest
und der Archivfehler messen unterschiedliche Eigenschaften.

Aufruf aus `NERVA_Modell/research`.

```bash
python3 -B -m intrinsic.h275_decaying_confirmation ../../.nerva-runs/e16-h275-copy-stratum /tmp/nerva-e20.json
```
