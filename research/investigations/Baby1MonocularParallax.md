# Baby-1 · Monokulare Tiefeninformation durch Eigenbewegung

## Kalibrierte seitliche Bewegung

Das Modell betrachtet die horizontale Koordinate eines ruhenden Punktes
`(X, Z)` vor einer Lochkamera mit festgehaltener Blickrichtung und optischer
Achse entlang `Z`. In beiden Aufnahmen liegt derselbe Punkt im Sichtbereich
und wurde richtig zugeordnet. Die horizontale Kameraposition ist zunächst
`C`, nach der Bewegung `C + b`. Die gemeinsame Brennweite `f` ist in
Pixeln angegeben. `X`, `Z`, `C` und die Basislänge `b` verwenden dieselbe
Längeneinheit, etwa Meter. `u` ist eine auf den Bildhauptpunkt bezogene
horizontale Koordinate in Pixeln.

```text
u(C) = f · (X − C) / Z
Δu   = u(C + b) − u(C) = −f · b / Z
```

Bei gemeinsamer positiver Brennweite und positiver Basislänge nach rechts
gilt für zwei Punkte mit positiver Tiefe genau dann `Δu₁ < Δu₂`, wenn
`Z₁ < Z₂`. Der nähere Punkt bewegt sich im Bild stärker nach links.
Bei bekannter Brennweite und Basislänge liefert `−f · b / Δu` seine
axiale Tiefe. Diese Tiefe misst den Abstand entlang der optischen Achse.
Ungefähre horizontale Verschiebung und euklidischer Abstand zum
Kamerazentrum sind damit separate Messgrößen. [Lean-Modul](../lean/Research/Perception/MonocularParallax.lean)

`VisibleMatch` setzt für beide Zeitpunkte eine vorhandene Beobachtung voraus.
Beide Bildkoordinaten müssen zur Projektion desselben Weltpunkts passen.
Die Voraussetzung macht Okklusion, Abwesenheit und eine falsche Zuordnung
prüfbar. Die Projektionsformel entscheidet diese Fälle selbst nicht.
Ein Modelltest zeigt, wie die Verwechslung eines Punkts mit einem
anderen sogar das Vorzeichen der gemessenen Bewegung umkehren kann.
[Modelltests](../validation/CheckMonocularParallax.lean)

## Kalibrierung und Gegenbeispiele

Bei einer in beiden Aufnahmen gemeinsamen affinen Auslese `a · u + p`
fällt der konstante Offset `p` beim Subtrahieren weg. Ein positiver
gemeinsamer Maßstab `a` erhält die Rangfolge, geht aber in die metrische
Tiefenrechnung ein. Eine unbekannte Basislänge lässt bei festem `f` nur
das Verhältnis `b/Z` aus der Verschiebung bestimmen. Werden bei
unveränderter Brennweite Szene und Querbewegung gemeinsam positiv skaliert,
bleiben beide Bildkoordinaten identisch.

Ein einzelnes Bild kann sogar die relative Tiefe zweier isolierter Punkte
mehrdeutig lassen. Das formale Gegenbeispiel hält ihre zwei
Projektionskoordinaten fest und vertauscht ihre Tiefenordnung durch
unterschiedliche Skalierung entlang ihrer Sichtstrahlen. Das Beispiel
betrifft zwei Bildpunktkoordinaten. Ein gerendertes Bild kann weitere
Hinweise wie bekannte Größe, Schatten oder Überdeckung enthalten.
Orthografische Querbewegung verschiebt jeden sichtbaren statischen Punkt
um denselben Betrag unabhängig von seiner Tiefe. Das ist eine Kontrolle
für die Information in der Verschiebung selbst.

| Satz | Reichweite |
| --- | --- |
| `lateral_shift`, `depth_order` | Vorzeichen und exakte strenge Tiefenordnung unter gleicher positiver Brennweite und Querbewegung |
| `matched_order` | Ordnung aus zwei Paaren tatsächlich vorhandener und geometrisch korrekt zugeordneter Bildkoordinaten |
| `depth_from_shift`, `affine_readout` | Metrische Tiefe bei bekannter Kalibrierung und Verhalten unter gemeinsamer affiner Auslese |
| `ray_scale`, `two_view_scale`, `unknown_baseline` | Gleiche statische Projektion auf einem Strahl, gemeinsamer Skalierungsfreiheitsgrad und Verhältnis bei unbekannter Basis |
| `same_image_depth_swap`, `orthographic_shift` | Gegenbeispiel bei isolierten statischen Punkten und fehlende tiefenabhängige Verschiebung im orthografischen Modell |

## Bezug zum Blender-Versuch

Eine Einzelbildkontrolle kann zwei übereinstimmende Projektionslagen mit
vertauschter Tiefenordnung verwenden. Zweite Aufnahmen nach bekannter
seitlicher Bewegung prüfen, ob der Unterschied dann in den tatsächlichen
Bildsignalen erscheint. Bei fixierter Blickrichtung eignen sich zusätzlich
eine unveränderte Kameraposition, eine wiederholte Aufnahme sowie
orthografische Projektion als getrennte Vergleichsbedingungen. Für den
geometrischen Messvergleich zählen nur sichtbare, richtig zugeordnete
Punkte. Verdeckungen und Zuordnungsfehler erhalten eigene Zähler.

Blender-Kameraposen und Tiefenwerte können die externe Kalibrierung und
Auswertung liefern. Das Modellergebnis bestimmt die zu erwartende
Richtung einer Bildverschiebung. Ob das native Gewebe sie aus seinen
sensorischen Reizen gewinnt, einer eigenen Bewegung zuordnet oder auf
unbekannte Szenen überträgt, ist eine empirische Frage. Eine vorzeichenbehaftete
Bilddifferenz an festen Rezeptoradressen und die Verschiebung eines über
zwei Bilder zugeordneten Punktes sind verschiedene beobachtbare Größen.
[Rekonstruktion abgetasteter Bildfolgen](../lean/Research/Perception/InformationPreservation.lean)
