# E-21 · Äußere Korrektur bei eigener Rückkopplung

[E-20](E-20-decaying-confirmation.md) ·
[Versuchscode](../../../NERVA_Modell/research/intrinsic/h275_external_validation.py)

## Modell und Kriterien

Das reduzierte Modell besteht aus einem Vorhersagewert, einem
Handlungsausgang und einer Umgebung. Der Regler führt beim
äußeren Reiz `x = 1` die Handlung `a = 1` aus, wenn der
Vorhersagewert mindestens 3/8 beträgt. Reiz und Handlung
sind binär. Die spätere Beobachtung ist

```text
y(x,a) = 1/4 + x/4 + a/4.
```

Der zu lernende Wert ist die Veränderung durch den äußeren
Reiz bei gleicher Handlung. Der Anfangswert 1/2 schreibt dem
Reiz zunächst auch die Folge der eigenen Handlung zu. Ein
Kontrollmodell mit `y(x,a) = 1/4 + a/2` erzeugt dieselben
Beobachtungen solange `a = x`, obwohl der Reiz dort keinen
direkten Effekt hat.

Beide Lernarme starten bei 1/2 und erhalten pro Fenster vier
Beobachtungen. Im natürlichen Arm wählt der Regler die
Handlung. Im zweiten Arm werden alle vier Kombinationen
aus Reiz und Handlung einmal vorgegeben. Die beiden
Differenzen bei festgehaltener Handlung müssen übereinstimmen.
Ihr Mittel bildet in diesem Fall die Referenz. Die abklingende
Bestätigung aus E-20 und die E-9-Aktualisierung bleiben gleich.
Der Lernkoeffizient wird nach jedem vollständigen Fenster
aktualisiert. Er verändert die Leitstärke einer Synapse nicht.

- Der natürliche Arm soll bei 1/2 bleiben, solange Reiz und
  Handlung dort vollständig gekoppelt sind.
- Der Arm mit unabhängiger Variation soll den Reizbeitrag 1/4
  bis auf 0,001 lernen. Die beiden Handlungsvergleiche sollen
  den Beitrag 1/4 der eigenen Handlung ergeben.
- In einer Gegenprobe mit einem zusätzlichen Term
  `−x a/2` soll der Reiz je nach Handlung entgegengesetzt
  wirken. Der Mittelwert darf hier nicht als gemeinsame
  handlungsunabhängige Referenz verwendet werden.

## Ergebnis

[Lean](../lean/Research/LocalDynamics/ExternalValidation.lean) beweist
die Mehrdeutigkeit der gekoppelten Beobachtungen und die Trennung
beider Effekte durch Vergleiche bei jeweils festem zweitem Faktor.
Ein gemeinsamer Reizkontrast existiert genau dann, wenn die
Differenz der beiden bedingten Reizkontraste null ist.

| Vergleich | Anfang | Vorhersage nach 512 Fenstern |
| --- | ---: | ---: |
| Reiz und eigene Handlung gekoppelt | 0,50 | 0,50 |
| Reiz und Handlung unabhängig variiert | 0,50 | 0,25 |

Bei gleicher Handlung betrug der gemessene Reizkontrast 0,25.
Bei gleichem Reiz betrug der gemessene Handlungskontrast
ebenfalls 0,25. Die zwei alternativen Umgebungen sind auf
der gekoppelten Spur exakt gleich. Mehr Beobachtungen
unter derselben Kopplung beseitigen diese Mehrdeutigkeit nicht.

In der Wechselwirkungsprobe ergaben sich bei den beiden
festen Handlungen +0,25 bzw. −0,25. Die gemeinsame Referenz
wurde ausgesetzt. Ein fehlendes Feld der Viererkombination
wurde ebenfalls als fehlende Referenz behandelt. Die
Korrektur setzt hier voraus, dass sich Reiz und Handlung
unabhängig variieren lassen und dieselbe Referenzfrage
unter beiden Handlungen sinnvoll ist. Bei einer
Wechselwirkung bleiben bedingte Vorhersagen möglich.
Die Handlungsgrenze im Modell dient der Rückkopplung.
Der Versuch wertet keinen Aufgabenerfolg im Debian-Gast aus.

Aufruf aus `NERVA_Modell/research`.

```bash
python3 -B -m intrinsic.h275_external_validation /tmp/nerva-e21.json
```
