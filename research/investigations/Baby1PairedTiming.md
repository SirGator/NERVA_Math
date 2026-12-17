# Baby-1 · Relative Rezeptorzeiten bei gleicher Impulsladung

In der signierten Differenzspur mit Faktor acht lagen die ersten Impulse
auf Adresse 342 und 344 in allen sechs untersuchten Debian-Konfigurationen
bei A auf 1175 und 1248 µs sowie bei B auf 1129 und 1217 µs. B besitzt einen
weiteren Impuls bei 2329 µs auf Adresse 342. Die folgenden Rechnungen
verwenden den Vorlagenvergleich mit ausschließlich den ersten Impulsen.
Beide Reizvorlagen besitzen damit dieselben zwei Adressen und zwei Impulse
der Amplitude 1,125. Die codierten Abstände betragen 73 und 88 µs.
[Messprotokoll und Eingangsdaten](https://github.com/SirGator/NERVA_Modell/tree/bcc0dcd13c92e3cd494adb9da150556f06872b73/research/baby1_copy/sensory_effect)

## Welche Zeitfehler das Signal erhält

`Research.ActionChoice.PairedTiming.relative_delay` zeigt, dass ein
gemeinsamer Zeitoffset aus der Differenz verschwindet. Feste Pfade
verschieben sie um die Differenz ihrer Laufzeiten. Zwei gleich lange Pfade
erhalten damit den Abstand, solange beide zugehörigen Erstankünfte
vorliegen. Die homologen Direktpfade des Versuchs haben 630, 790 und
550 µs nominelle Laufzeit je Abschnitt. Seitliche Pfade, unterschiedliche
Spikeselektion, weitere Impulse und Ausfälle können die Annahmen verletzen.

`Research.ActionChoice.PairedTiming.gap_mem_iff` beschreibt alle ganzzahligen
Abstände bei unabhängig und symmetrisch beschränkten Zeitfehlern. Bei
Schranken r₁ und r₂ sind alle Abstände von g − (r₁+r₂) bis g + (r₁+r₂)
erreichbar. `Research.ActionChoice.PairedTiming.ordered_gap_decoder_iff`
wendet das bestehende Decodierkriterium auf diese Mengen an. Ein Ausleser
des vorzeichenbehafteten Abstands kann beide Vorlagen genau dann unter
jeder zugelassenen Störung unterscheiden, wenn sich die beiden Mengen
gar nicht überlappen.

| Unabhängige Grenze je Impuls | Möglicher Abstand A | Möglicher Abstand B | Universell aus dem Abstand trennbar |
| --- | ---: | ---: | --- |
| ±3 µs | 67–79 µs | 82–94 µs | Ja |
| ±8 µs | 57–89 µs | 72–104 µs | Nein |
| ±40 µs | −7–153 µs | 8–168 µs | Nein |

Ein gemeinsamer Offset von −40 µs verschiebt A auf (1135, 1208).
Die absolute L1-Distanz zu B beträgt dann 15 µs und die zu A 80 µs.
Ein gemeinsamer Offset von +40 µs verschiebt B auf (1169, 1257) mit
denselben Distanzen zu den jeweils anderen Vorlagen. Der feste absolute
Vorlagenvergleich wählt in beiden Fällen die falsche Klasse, obwohl die
relativen Abstände 73 und 88 µs erhalten bleiben. Das Gegenbeispiel
betrifft diese absoluten Rezeptorvorlagen. Die Störungsgrenzen sind
Modellannahmen und wurden in Debian nicht gemessen.

## Gemessener Transport der frühen Impulse

In sechs der 18 gepaarten Ausgangszustände lieferten beide homologen
Empfängerzellen die vollständigen A/B-Vorlagen. Alle sechs Zustände
gehörten zum selben Netzstart und nutzten dieselbe Rezeptorzeitform.
Die störungsfreien Empfängerzeiten lagen jeweils 1.420 µs nach dem
Rezeptorimpuls. In diesen sechs Zuständen war bei unabhängiger Störung
bis ±8 µs der absolute Summenabstand in 96/96 Proben korrekt. Der
relative Abstand lag bei 75/96. Beim gemeinsamen Versatz um ±40 µs
waren es 12/24 absolut und 24/24 relativ. In den übrigen zwölf Zuständen
fehlten vollständige Empfängerantworten. Als Fehler mitgezählt lassen
sie den absoluten Vergleich bei ±8 µs auf 96/288 Experimentiervorgänge
und sechs von 18 Zuständen fallen. Damit verfehlte der Versuch beide
vorgegebenen Kriterien. Die Vorlagenzuordnung wurde extern gemessen.
[Transportversuch](https://github.com/SirGator/NERVA_Modell/blob/main/research/baby1_copy/temporal_transport/README.md) ·
[Störungsarme](https://github.com/SirGator/NERVA_Modell/blob/main/research/baby1_copy/temporal_transport/results/jitter.csv) ·
[Primärkriterium](https://github.com/SirGator/NERVA_Modell/blob/main/research/baby1_copy/temporal_transport/results/gate.csv)

## Bedingter neuronaler Ausleser

Mit einer hypothetischen Zusatzlaufzeit von 73 µs am Pfad für Adresse 342
liegt A nach `Research.ActionChoice.PairedTiming.centered_separation` bei
unabhängigen Fehlern von höchstens 3 µs je Impuls im Betragsabstand 0–6 µs,
B bei 9–21 µs. Bei gleichem Betrag der Pulse spielt für das reduzierte
Zellmodell die Reihenfolge nach diesem Ausgleich keine Rolle.
`Research.ActionChoice.PairedTiming.passive_coincidence_separator` nutzt
die geprüfte Abnahme des Zweipulspotentials mit wachsendem Abstand.
Für jede positive passive Zeitkonstante existiert bei zwei gleich starken
erregenden Pulsen eine feste Schwelle mit striktem Abstand zu den
Antworten beider Gap-Intervalle. Ein einzelner Puls unterschreitet sie.
Das Modell setzt den Anfangsantrieb null, passive Integration bis zur
zweiten Ankunft und ausbleibende weitere Eingänge voraus.

Die zusätzliche Pfadlaufzeit und die Schwellwahl sind ein reduziertes
Modell. Der Transportversuch verwendet das ursprüngliche
Gewebe, absolute Receiver-Vorlagen und eigene Jitterarme. Für eine
experimentelle Prüfung des Modells wären Ankunftspaare im selben
Zielneuron, identische zugestellte Amplituden und die wirksame Schwelle
vor dem zweiten Puls zu messen. Die Gleichheit der Eingangsladung allein
liefert diese Voraussetzungen nicht.

[Lean-Modell](../lean/Research/ActionChoice/PairedTiming.lean) ·
[Sieben Modelltests](../validation/CheckPairedTiming.lean)

```bash
lake build Research.ActionChoice
lake env lean -DwarningAsError=true research/validation/CheckPairedTiming.lean
```
