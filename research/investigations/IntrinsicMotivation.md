# Wann spricht eine Tastenwahl für Neugier?

[Lean-Prüfung](../validation/CheckIntrinsicMotivation.lean) · Theoretische Kontrollen vor der Messung. Die Beispiele enthalten keine Messwerte von NERVA.

## Was ein Seitentausch prüft

A bewegt den linken Block, D den rechten. Ruhe lässt beide stehen. Ein Block folgt dem Zyklus 0 → 1 → 2 → 3 → 0. Der andere wechselt unter den drei übrigen Positionen. Jeder Schritt verändert bei gleich hellen, disjunkten Blöcken genau zwei Blockflächen.

Beide Durchläufe starten mit demselben Netzzustand samt Zufallszustand, denselben Anfangsbildern und vertauschten Bewegungsregeln. Dieselbe Zufallsfolge wandert mit der Regel. Pro vorher festgelegter Zeithälfte zählen wir A als +1, D als −1 und Ruhe als 0. Von der Summe mit Zyklus links ziehen wir die Summe mit Zyklus rechts ab. Positive Werte weisen Richtung Zyklus. Beide Tastenzahlen und die Ruhezeiten gehören daneben.

**Ein System, das pro Seite nur Helligkeit und Änderungsumfang erhält, erzielt exakt null Differenz** (`blind_swap`). Für jede gleiche bisherige Tastenfolge sind diese Reize gleich. Das bleibt bei Gedächtnis und Anpassung so. Sobald sich die Aktionen unterscheiden, können die beobachteten Änderungsraten auseinanderlaufen. Für die Kontrolle muss die Gleichheit an der tatsächlich gemessenen Schnittstelle gelten. Verschluckte Bilder, Bewegungsrichtung und ortsabhängige Sensoren verdienen eigene Prüfungen.

Schon ein fester Ortsvergleich ohne Lernen kann eine Präferenz vortäuschen. Starten beide Blöcke auf 0, erreicht nach je einer Probe der zyklische Block immer Position 1. In zwei von drei gleich wahrscheinlichen Fällen erreicht nur er sie (`cue`). Deshalb auch unbekannte permutierte Kreise prüfen, Anfangspositionen variieren und auswerten, wie oft überhaupt beide Seiten erprobt wurden. Paare ohne Erkundung bleiben in der Hauptauswertung.

## Neuigkeit und Lernfortschritt trennen

* **Gewöhnung.** Eine lokale Antwort wird bei jedem Auftreten mit q multipliziert, mit 0 < q < 1. Bei Abwesenheit schrumpft ihr Abstand zu 1 um denselben Faktor. Die Antwort sinkt bei Wiederholung. Nach g fehlenden Takten erreicht sie mindestens 1 − qᵍ (`habituation`, `return_floor`). Bei q = ½ und drei Lücken sind es mindestens ⅞, sogar für die sichere Rückkehr im Zyklus. Wiederkehrabstände des konkreten Merkmals mitmessen.
* **Lernen.** Zwei eingefrorene Vorhersagen vor und nach der Erfahrung auf denselben neuen Übergängen vergleichen. Als Gewinn zählt alter Fehler minus neuer Fehler einschließlich Rückschritten. Sind bedingt auf die Vorgeschichte drei Nachfolger gleich wahrscheinlich, haben beide zulässigen Tipps ⅔ Fehlerrate. Bei verschiedenen Tipps beträgt der mittlere Gewinn null. Wer nur positive Verbesserungen zählt, meldet ⅓ (`noise_loss`, `noise_gain`). Für einen festen Pseudozufallslauf sind das Modellwerte. Ohne unabhängig geprüfte Vorhersagen bleibt Lernfortschritt offen.
* **Stabilität.** Falls A erst bei einem gemessenen Antrieb ab h und D höchstens bei −h ausgelöst wird, kostet jeder direkte Seitenwechsel mindestens 2(h − e) an tatsächlicher Änderung des Antriebs, sofern der Messfehler höchstens e < h beträgt (`switch_budget`). Bei e = h genügt Messrauschen. Dauerhaftes A kann jede Wechselgrenze einhalten. Daher Seitenabdeckung, Wechsel und Ruhe getrennt berichten. Die Schwellenannahme muss am Decoder geprüft werden.

Ein reproduzierbarer Seiteneffekt zeigt eine Verhaltenspräferenz unter den geprüften Bedingungen. Für eine Erklärung durch intrinsische Motivation wäre zusätzlich zu prüfen, ob eine gezielte Änderung des vermuteten internen Signals die Präferenz bei vergleichbarer Motoraktivität verändert.

Einzelprüfung im Wurzelverzeichnis von NERVA_Math

```bash
lake env lean -DwarningAsError=true research/validation/CheckIntrinsicMotivation.lean
```
