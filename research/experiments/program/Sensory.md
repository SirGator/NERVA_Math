# D · Welche Rückmeldung darf ein Gewebe als Widerlegung werten?

Der [Versuch](sensory.py) führt die beiden Gewebe mit insgesamt 20 Zellen
aus [E-14](../E-14-debian-continuity.md) ab dem Zwischenstand nach 12.288
Fenstern fort. Das Experiment benutzt den numerischen Lehrplan aus E-13.
Die Wahl des nächsten Reizmusters ist eine geregelte Aktion im
Versuchsprogramm. Sie öffnet keine Anwendungen auf dem Desktop.
Das historische optische H275-Protokoll wird getrennt ausgewertet.

## Vergleich

Fünf Kopien beginnen mit denselben Gewichten, Membranpotenzialen und
Relaiszuständen. Die SHA-256-Prüfsumme des Zwischenstands muss
`b9e8af44036851be0788e908f9e713d1a6bf52d7fdd20973140c959f9ddb207f`
sein. Fehlt die lokale Datei, rekonstruiert der Versuch sie mit E-13
und prüft denselben Wert. Danach laufen alle vier Phasen je Arm ohne
Zustandsrücksetzung durch.

* **Speicherung unter Sensorausfall.** In den ersten 256 Fenstern fehlt
  dem Lernmechanismus die Messung der Referenz. Die äußeren Reize und
  der interne Rücklauf bleiben aktiv. Bei `skip` pausiert das Update
  vollständig. Bei `zero` wird der fehlende Wert als gemessene Null
  verarbeitet. Der Ausfall ist hier durch die Versuchsbedingung bekannt.
* **Kosten der Exploration.** Bei gleicher Zahl gewählter Reize
  durchläuft `cycle` die sechs Muster der Reihe nach. `active` wählt
  zweimal pro Dreierfolge das Muster mit dem höchsten zuletzt
  beobachteten absoluten Vorhersagefehler, summiert über beide Gewebe.
  Der erste Reiz jeder Dreierfolge und Gleichstände gehen an das am
  längsten ungeprüfte Muster. Während des Ausfalls kommen keine neuen
  Fehlerwerte in die Auswahl. Die Entscheidung verwendet keine
  Ergebnisse der zehn Prüfaufgaben.
* **Anpassung und Rückkehr.** Auf 1.024 Fenster mit wiederhergestellter
  Referenz folgen 1.024 mit vertauschten Messzeitpunkten und 1.024 in
  der anfänglichen Zuordnung. Eine fünfte Kopie `frozen` durchläuft die
  zyklischen Reize mit eingefrorenen Gewichten.

Pro Fenster stehen sechs Präsentationen zur Verfügung. Damit eine
vorherige Beobachtung bereits die nächste Handlung beeinflussen kann,
wird nach jeder Präsentation mit Schrittweite 0,25/6 aktualisiert.
E-14 hatte den Mittelwert über ein vollständiges Fenster benutzt.
Jeder Arm erhält 19.968 Präsentationen bzw. 179.712 Simulationstakte.
An Zweierpotenzen innerhalb jeder Phase prüfen wir Zustandskopien auf
zehn ungezeigten Hinweisgruppen. Ein Treffer verlangt die korrekten
Antworten beider Gewebe. Die Zeit bis zum ersten vollständigen
Prüfergebnis ist durch dieses Messraster begrenzt.

## Messung

Ein frischer Debian-13-Live-Gast mit Kernel
`6.12.117+deb13-amd64` führte alle fünf Arme aus und fuhr anschließend
herunter. Der Kontrolllauf auf dem Host und das erneute Einlesen des
Gastergebnisses lieferten dieselben Messkurven, Aktionshäufigkeiten
und Endzustandsprüfsummen. Das ist eine deterministische Wiederholung.
Die fünf Arme teilen denselben Startzustand.

| Arm | Vor Ausfall | Nach Ausfall | Nach Wiederherstellung | Neue Zuordnung | Rückkehr |
|---|---:|---:|---:|---:|---:|
| Zyklisch, Update ausgesetzt | 10 | 10 | 10 | 10 | 10 |
| Zyklisch, fehlender Wert als Null | 10 | 1 | 10 | 10 | 10 |
| Fehlergesteuert, Update ausgesetzt | 10 | 10 | 10 | 10 | 10 |
| Fehlergesteuert, fehlender Wert als Null | 10 | 1 | 10 | 10 | 10 |
| Eingefroren | 10 | 10 | 10 | 1 | 10 |

Alle vier plastischen Arme erreichten bei vertauschter Zuordnung am
Messpunkt 512 erstmals 10/10. Die adaptive Auswahl zeigte auf diesem
Raster keinen Geschwindigkeitsvorteil. Bei Nullersatz sank die Leistung
bereits am Messpunkt 32 auf 1/10. Die größte absolute Gewichtsänderung
während des Ausfalls erreichte dann rund 0,906. Nach Wiederherstellung
erreichten beide betroffenen Arme am Messpunkt 512 wieder 10/10.
Der Erhalt bei ausgesetztem Update folgt konstruktiv aus der unveränderten
Gewichtsmatrix. Offen bleibt, wie das Gewebe eine fehlende Messgelegenheit
ohne vorgegebenes Verfügbarkeitssignal erkennt.

## Optische Referenz und Reichweite

Liegt das archivierte H275-Desktopprotokoll aus
`Kontinuitaet-20261214-fortgesetzt` vor, prüft das Werkzeug dessen
festgelegte Audit-Prüfsumme, die Paarung der Aufgaben und die Verkettung
von drei gespeicherten Zustandsübergängen mit insgesamt 51 Fenstern.
Bei zurückgesetztem und bei fortgeführtem Zustand gelangen jeweils
drei von vier Aufgaben. Beide Arme verfehlten dieselbe neue
Frageformulierung. Der Werkzeuglauf übernimmt die vorhandenen
Bildbewertungen. Eine neue optische Messung oder ein Lernvergleich
der Modelle A bis F auf dem Desktop steht aus.

## Reproduktion

Vom gemeinsamen Projektverzeichnis aus. Für einen neuen Gast muss
das zugehörige Verzeichnis `d.guest` frei sein. Der vorhandene
[E-14-Launcher](../run_debian_continuity.py) startet Debian 13 Live
mit 2 GiB RAM, zwei virtuellen CPUs und ohne Netzwerkkarte oder
beschreibbare Gastplatte. Das Zeitlimit beträgt 240 Sekunden.

```bash
experiment=NERVA_Math/research/experiments/program/sensory.py
python3 -B "$experiment" --live --out .nerva-runs/e39-reproduction/d.json
python3 -B "$experiment" --guest-result .nerva-runs/e39-reproduction/d.guest/result.json --out .nerva-runs/e39-reproduction/recheck.json
python3 -B "$experiment" --out .nerva-runs/e39-reproduction/local.json
python3 -B -m unittest discover -s NERVA_Math/research/experiments/program -p test_sensory.py
```

Der Modus in `source.mode` unterscheidet den Gastlauf `debian_live`,
das Einlesen eines vorhandenen Gastresultats `debian_archive` und die
lokale Ausführung `local`. Die optische Referenz ist im Feld
`desktop_reference` separat ausgewiesen. Fehlt das Archiv,
erscheint dort `archive_unavailable`.
