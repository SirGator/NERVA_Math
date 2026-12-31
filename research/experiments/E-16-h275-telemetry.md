# E-16 · Kontaktmessung im H275-Beobachter

[Stufe E-15](E-15-native-evidence.md)

## Vorab festgelegte Prüfung

Ein separater H275-Build erhält eine optional aktivierte, rein
beobachtende Messung des gepackten Kerns. Sie schreibt eine
Nebendatei. Das bisherige Ausgabeprotokoll, die Lernlogik, die
Zellstruktur und das Checkpointformat bleiben unverändert.

Je Region werden zwölf Zielzellen vorab ausgewählt. Vier Positionen
liegen am Anfang der Region, acht weitere in festen Abständen
innerhalb der Region. In jedem Takt werden der visuelle Eingang,
die Aktionskopie und die vier signierten rekurrenten Ankünfte
getrennt erfasst. Bei einer tatsächlich aufgerufenen Integration
erfasst die Diagnose den fortgeschriebenen Membranwert vor den
Ankünften und den Zustand nach der Integration. Für Leerzeitschritte
wird keine Integration vorgetäuscht.

1. Im Nachlauf archivierter Debian-Daten müssen alle 51 Sensorfenster
   mit und ohne Diagnose dieselben nativen Beobachtungen liefern.
   Alle drei resultierenden Checkpoints müssen byteidentisch mit
   dem Archivstand sein. Die Laufzeitangabe je Takt ist variabel.
2. Die Eingangsbestandteile müssen die native Eingangssumme ergeben.
   Bei passiver Dynamik muss der gemessene Potenzialwert zusammen
   mit Eingangssumme, Schwelle und Refraktärbedingung die
   protokollierte Spike-Entscheidung reproduzieren.
3. Für jede erfasste rekurrente Ankunft wird nach einem und nach
   zwei Takten geprüft, ob am selben Ziel eine verwertbare,
   tatsächlich angekommene visuelle Referenz vorliegt. Eine bloße
   Aktionskopie zählt nicht als visuelle Referenz. Für verfügbare
   Referenzen vergleichen wir das Vorzeichen der E-15-Evidenz aus
   der visuellen Ankunft mit dem aus der ungefilterten Eingangssumme.

Der Nachlauf erhält die originalen sensorischen Frames und
ausgeführten Aktionen. Er aktiviert keine Lernregel und
beobachtet keine veränderte Desktop-Entwicklung.

## Ergänzende Stichprobe für Aktionskopien

Die zuerst gemessenen 96 Zellen hatten keinen zugeordneten
Aktionskopiekanal. Für einen zweiten Nachlauf wird deshalb
pro vorhandenem Kanal zusätzlich die erste ihm zugeordnete
Kernzelle nach Zellenindex ausgewählt. Die Auswahl benutzt
die feste Verschaltung und keine Messwerte oder ausgeführten
Tasten. Wir prüfen die beiden Stichproben getrennt.
Aktionskopien werden dabei weiterhin gesondert ausgewiesen
und erfüllen das visuelle Referenzkriterium nicht.

## Messung

Alle elf generierten H275-Quelldateien entsprachen den
archivierten Prüfsummen. Der unveränderte Neu-Build reproduzierte
den gespeicherten Nachlauf. Auch der Diagnose-Build reproduzierte
in beiden Betriebsarten jeweils alle 51 Beobachtungen und die
drei vollständigen End-Checkpoints. Die 96 regulären Zielzellen
lieferten mit und ohne die ergänzende Stichprobe dieselben
lokalen Messwerte.

Über 1632 Takte wurden 204.000 Zellen-Takt-Paare erfasst.
Die Auswertung prüfte die Summen aller Eingangsbestandteile
und rekonstruierte sämtliche 57.824 Integrationen und 12.215
Spikes der Stichprobe. Kein betroffener Takt lag in der
Refraktärzeit. Der Taktabstand von 10 ms übersteigt hier die
Refraktärzeit der beobachteten Kernzellen.

| Stichprobe | Abstand | Rekurrente Ankünfte mit Probe im selben Durchgang | Visuelle Referenz vorhanden | Strikter Vorzeichenwechsel durch Filterung |
| --- | ---: | ---: | ---: | ---: |
| 96 reguläre Ziele | 10 ms | 37.709 | 3.412 (9,05 %) | 49 |
| 96 reguläre Ziele | 20 ms | 37.652 | 3.506 (9,31 %) | 44 |
| 29 Ziele mit Aktionskopie | 10 ms | 12.545 | 1.587 (12,65 %) | 26 |
| 29 Ziele mit Aktionskopie | 20 ms | 12.521 | 1.589 (12,69 %) | 36 |

Die Nenner zählen einzelne Kontaktankünfte mit einem
späteren beobachteten Takt im selben Durchgang, auch wenn
dieser Takt ohne Integration oder ohne visuellen Eingang ist.
Mehrere Kontaktankünfte an dieselbe Zelle im selben Takt
werden einzeln gezählt. Die 19 gemessenen Aktionskopien
blieben eine eigene Kategorie. Bei je drei Kontaktankünften
pro geprüftem Abstand lag im Messtakt eine Aktionskopie
ohne visuelle Ankunft vor. Diese Fälle wurden übersprungen.

Die markierte Referenz ist im gepackten H275-Kern erfassbar,
nach beiden gewählten Zeitabständen jedoch selten. Ihre
Anwesenheit sagt noch nichts über die Aufgabenrelevanz aus.
Insbesondere kann ein visueller Eingang aus den Folgen einer
eigenen Handlung stammen. Die Vorzeichenwechsel belegen den
Unterschied der beiden Messregeln auf derselben archivierten
Spur. Sie messen keinen Lernerfolg und keine alternative
Entwicklung nach einer geänderten Motorentscheidung.

## Reproduktion

Die Rekonstruktion benutzt die im lokalen Git gespeicherten
historischen Versionen und das geprüfte H272-Retinaartefakt.
NumPy, Pillow und igraph werden wie in den vorhandenen
Archivwerkzeugen benötigt. Vom gemeinsamen Projektordner aus.

```bash
nerva_root="$PWD"
nerva_build=/tmp/nerva-h275-e16
nerva_archive="$nerva_root/stuff/Messungen/Beobachtung/20261212"
cd "$nerva_root/NERVA_Modell/research"
python3 -B -m intrinsic.h275_evidence_source "$nerva_build" --archive "$nerva_archive/Intrinsic"
python3 -B -m intrinsic.h275_evidence_build "$nerva_build/observer" "$nerva_archive/Intrinsic/H275"
python3 -B -m intrinsic.h275_evidence_replay "$nerva_build/observer/target/release/examples/h275_evidence" "$nerva_archive/Intrinsic" "$nerva_archive/DebianEntwicklung/Kontinuitaet-20261214-fortgesetzt" "$nerva_build/result"
python3 -B -m intrinsic.h275_evidence_summary "$nerva_build/result"
```
