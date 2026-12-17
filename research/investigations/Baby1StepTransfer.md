# Richtiger Tiefenrang trotz falscher Verschiebungsweite

Eine Vorhersage kann die Reihenfolge zweier Bewegungsbeträge richtig wiedergeben und dabei beide Beträge verfehlen. Die [Lean-Sätze](../lean/Research/Perception/StepTransfer.lean) trennen diese Kriterien für drei aufeinanderfolgende Bilder A, B und C.

## Zwei seitliche Schritte

Eine Lochkamera mit konstanter positiver Brennweite f verschiebt sich zuerst um s, dann um t. Für einen stationären Punkt in konstanter positiver Tiefe z sind die Verschiebungsbeträge f·|s|/z und f·|t|/z. Vorausgesetzt sind reine Querbewegung ohne Drehung und derselbe sichtbare, korrekt zugeordnete Punkt in allen Bildern.

- `magnitude_transfer_iff` zeigt, dass die Übernahme des Betrags aus A→B für B→C genau bei |s| = |t| stimmt. Bei einer Umkehr gleicher Länge stimmt der Betrag trotz umgekehrten Zeichens.
- `order_preserved` überträgt die [strikte Tiefenordnung](Baby1SymmetricParallax.md) für alle von null verschiedenen Schritte. Für zwei verschiedene Tiefen und ungleiche Schrittlängen folgt mit `rank_without_size`, dass die Reihenfolge erhalten bleibt, obwohl beide übernommenen Beträge falsch sind.
- Bei Stillstand im zweiten Schritt fallen beide Beträge auf null. Dann kann eine vorherige strikte Ordnung verschwinden.

Im Rechenbeispiel mit f = 800 Pixeln, Tiefen 4 und 8 und Schritten +0,20 und −0,30 ergeben sich zuerst 40 und 20 Pixel, dann 60 und 30 Pixel. Wer die alten Beträge übernimmt, verfehlt die neuen um 20 und 10 Pixel. Das Beispiel verwendet Modellparameter. Die Aussagen betreffen exakte Projektionskoordinaten vor Rasterung und neuronaler Auslese. Ein Test sollte Richtung, Rang und Abweichung der Beträge getrennt angeben.

## Vertauschte Tiefen bei gleichem B

Ein Paar verlangt verschiedene Ränge, während das mittlere Bild B und die folgende Aktionskopie jeweils identisch sind. Die Spezialisierung `middle_action_exclusion` von [Research.Grounding.identifiable_iff](../lean/Research/Model/Grounding.lean) schließt zwei richtige Antworten desselben deterministischen Lesers allein aus B und Aktion aus. Das gilt auch für eine nachgelagerte Auswahl der Messorte, sofern sie in beiden Fällen gleich ist. Bei zusätzlichen Eingängen wie A, abweichenden Gedächtniszuständen oder unterschiedlichen Messfenstern muss die Gleichheit des vollständigen Schlüssels neu geprüft werden.

Im [veröffentlichten Formtransfer](https://github.com/SirGator/NERVA_Modell/blob/f38c2ae4d1d2642c75f5f436a1249d0b794e4a12/research/action_effect/active_blender/debian_viewport/parallax/shape_transfer/NATIVE.md) erfüllten vier Paare die Bedingung für B, Aktion und Messfenster. Eine feste Rangantwort je Paar kann höchstens vier der acht Einzelfälle und kein vollständiges Paar treffen. Das Gewebe hatte zusätzlich Zugang zu A. Es erreichte vor C acht richtige Bewegungszeichen, vier richtige Ränge und kein vollständig richtiges Rangpaar. Die gleiche Trefferzahl beweist weder, dass das Gewebe A ignorierte, noch, dass es die Tiefenordnung daraus ableitete. Der geometrische Satz belegt keine Lernleistung.

## Prüfung

Die [sieben Modelltests](../validation/CheckStepTransfer.lean) umfassen gleich lange Schritte, Umkehr, Stillstand, Größenwechsel und den Unterschied zwischen einem gemeinsamen und einem erweiterten Beobachtungsschlüssel.

```bash
lake build Research.Perception.StepTransfer
lake env lean -DwarningAsError=true research/lean/Research/Perception/StepTransfer.lean
lake env lean -DwarningAsError=true research/validation/CheckStepTransfer.lean
```
