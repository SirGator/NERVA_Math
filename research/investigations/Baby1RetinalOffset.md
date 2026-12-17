# Baby-1 · Sichtbare Versatzpaare im retinalen Raster

Im veröffentlichten Blender-Versuch waren alle 12 Vorhersagen am erlernten
Mittelpunkt vollständig. Beim Abruf zu einer ungesehenen Folgeansicht und
bei der Rückkehr aus einer ungesehenen aktuellen Ansicht waren jeweils
0 von 12 vollständig. Die Geschichte der Eigenbewegung half am bekannten
Mittelpunkt. Für die neuen Ansichten blieb der Transfer aus.
[Bewegungsgeschichte und Transfer](https://github.com/SirGator/NERVA_Modell/blob/e529725a88f348054d3f78fe4681b32ece653b92/research/action_effect/active_blender/TRANSFER.md)

## Gleiche Kanäle an versetzten Orten

Eine Stichprobe gehört zu einem Gitterort und einem Rezeptorkanal. Das
endliche Suchfeld vergleicht ausgewählte Stichproben relativ zu einem
Anker `a` für den Kandidatenversatz `d`. Es zählt eine Übereinstimmung,
wenn beide Werte vorliegen und gleich sind. Der Vergleich benutzt vor
und nach der Bewegung denselben Kanal. Ort und Versatz verwenden
Rasterzellen als Einheit. Die Anzahl der Übereinstimmungen ist eine
dimensionslose ganze Zahl.

Verschieben sich beide Eingaben gemeinsam um `s`, folgt der Anker um
`s` und der Kandidatenversatz bleibt gleich. Verschiebt sich die erste
Eingabe um `s` und die zweite um `t`, lautet der entsprechende Kandidat
`d + t − s`. Der Satz für ein festes Sichtfenster setzt voraus, dass
die ausgewerteten Endpunkte an ihren ursprünglichen und verschobenen
Positionen im Fenster liegen. Er vergleicht dieselben relativen
Stichproben. Eine räumliche Drehung oder ein durch verschiedene Tiefen
inhomogenes Bewegungsfeld kann ihre Versatzstruktur ändern.
[Geometrisches Modell der kalibrierten Querbewegung](Baby1MonocularParallax.md)

Ein Zuschnitt kann Treffer entfernen. Zwei fehlende Werte ergeben
keinen Treffer. Ein Feld nahe am Bildrand kann dadurch weniger
auswertbare Paare liefern als im Bildinneren. Die Zähler für Überdeckung
und tatsächlich verfügbare Stichproben sind bei einem Vergleich an der
Grenze getrennt festzuhalten.

## Mehrdeutige Korrespondenz

Ein voller Trefferwert bestimmt höchstens einen Kandidaten, wenn der
beobachtete gemeinsame Ausschnitt über den Kandidaten injektiv ist.
Diese Voraussetzung betrifft die über das Suchfeld verteilte Beobachtung.
Ein unvollständiger Trefferwert kann auch bei verschiedenen Ausschnitten
gleich sein. Eine periodische Textur kann dagegen selbst über das gesamte
Suchfeld identische Werte bei mehreren Versätzen erzeugen. Das zyklische
Beispiel mit vier Orten liefert bei Versatz 0 und 2 jeweils vier Treffer.
Das zweite Gegenbeispiel verschiebt eine Marke unterschiedlich weit aus
einem zusammenhängenden Sichtfenster. Beide zugeschnittenen Bilder bleiben
im Fenster beobachtbar und sehen dort gleich aus.

## Bezug zum lokalen nativen Versuch

Der vorgesehene Vergleich verwendet ein Raster von 32 × 20 Zellen,
sechs signierte RGB-Kontrastkanäle pro Ort und die horizontalen Versätze
−2, −1, +1 und +2 Zellen. Eine horizontale Zelle entspricht 40 Bildpixeln.
Der Seitenschritt der Kamera misst getrennt davon 0,25 Szeneneinheiten.
Der Versuch vergleicht gespeicherte Vorher- und
Nachher-Aktivität. Im reduzierten Modell gilt ein aktiver Träger als
vorhandener Einheitswert. Aus den beiden Orientierungen des lokalen
Paars entsteht ein Richtungssignal, wenn genau eine übereinstimmt.
Der Tausch beider Zeitbilder vertauscht die Richtungsbits. Gleiche
Zeitbilder lassen beide Richtungsbits stumm. Diese Identitäten setzen
den exakten Vergleich und die wechselseitige Unterdrückung voraus.
Sie treffen keine Aussage über Schwellen, synaptische Laufzeiten,
Plastizität oder die Übertragbarkeit der nativen Schaltung.
Der Drehvergleich mit festem Kamerazentrum kann ebenfalls
Bildbewegung auslösen. Er prüft gesondert, welche Richtungsbefunde
auch außerhalb kalibrierter Querbewegung auftreten.

| Satz | Reichweite |
| --- | --- |
| `shifted_score`, `joint_visible_score` | Verschiebung von Anker und Kandidat im Gitter, mit Sichtbarkeitsbedingungen beim festen Bildrand |
| `cropped_match`, `crop_score_le`, `visible_score` | Einzelner Treffer und Zählschranke bei Sichtfenstern |
| `full_iff`, `unique_perfect` | Vollständiger Trefferwert und bedingte Einzigartigkeit eines Kandidaten |
| `periodic_score`, `cyclic_ambiguity`, `crop_collision` | Gleichstand bei wiederkehrender Struktur und Informationsverlust durch einen endlichen Bildausschnitt |
| `direction_swap`, `stationary_silence` | Lokaler Richtungsvergleich unter Zeitumkehr und bei unveränderter Eingabe |

Die [Modelltests](../validation/CheckRetinalOffset.lean) decken gemeinsame
und verschiedene Verschiebungen, Bildränder, fehlende Werte, volle und
partielle Gleichstände sowie das Richtungssignal ab. Das [Lean-Modul](../lean/Research/Perception/RetinalOffset.lean)
beschreibt die formale Vergleichsregel. Die ältere
[Gittergeometrie](../lean/Research/Generalization/PerceptualInvariance.lean)
sichert bereits die Verschiebung eines relativen Koordinatenabstands.
