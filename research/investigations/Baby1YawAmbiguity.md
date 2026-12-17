# Baby-1 · Bildverschiebung bei Kameradrehung

Im veröffentlichten Blender-Versuch stimmte die Richtungsausgabe der festen
lokalen Schaltung bei 16 von 16 zurückgehaltenen Querbewegungen und bei
16 von 16 Drehungen mit festem Zentrum. Nur im getrennten Querbewegungsarm
wurde der stärkere Anteil großer Versätze mit dem jeweils näheren Farbkörper
verglichen. Die Beobachtung motiviert die Unterscheidung zwischen relativer
Bildbewegung und axialer Tiefe.
[Beobachtete Bewegungsrichtungen und Versätze](https://github.com/SirGator/NERVA_Modell/blob/51144a9b3d3f1a117e60c9710f11c0678fa82e33/research/action_effect/active_blender/local_motion/README.md)

## Zwei Projektionen

Die dimensionslose horizontale Koordinate `x = X/Z` misst die Bildlage
relativ zum Hauptpunkt in Einheiten der Brennweite. Reine horizontale
Drehung bei festem optischem Zentrum wird durch `t = tan(θ)` beschrieben.
Für die gewählte Vorzeichenkonvention und `cos(θ) > 0` haben die
gedrehten Koordinaten einen gemeinsamen positiven Kosinusfaktor.
Nach dessen Kürzung bleiben `X − t·Z` und `Z + t·X`. Im vorderen
Projektionschart setzt die Beobachtung `Z > 0` und `1 + t·x > 0` voraus.
Als horizontale Apertur fordert das Modell `|x| ≤ h` und `|x′| ≤ h`.
Es setzt dieselben sichtbar zugeordneten Punkte in beiden Bildern voraus.

```text
x′ = (x − t) / (1 + t·x)
Δx = −t·(1 + x²) / (1 + t·x)
```

In diesem Modell ändert die axiale Tiefe bei festem Strahl die Drehwirkung
nicht. Bei gleicher Tiefe können unterschiedliche Bildlagen verschiedene
Verschiebungsbeträge erzeugen. Das kompakte Beispiel mit `h = 3/5`,
`t = 1/10` und den Bildlagen 0 und 1/2 ergibt bereits die unterschiedlichen
Beträge `1/10` und `5/42`. Bei Querbewegung mit festgehaltener Orientierung
lautet die normierte Verschiebung dagegen `−b/Z`. Eine gemeinsame positive
Brennweite multipliziert beide Arten der Verschiebung mit demselben
Pixelfaktor. [Lochkameramodell der Querparallaxe](Baby1MonocularParallax.md)

## Zwei Beträge mit zwei möglichen Ursachen

Das formale Beispiel verwendet `t = 11/60`, horizontale Apertur
`h = 5/4` und die anfänglichen Bildlagen 0 und 6/5. Die beiden Punkte
liegen im Dreharm auf Tiefe 2. Die seitlich verschobene Kamera im
Vergleichsarm bewegt sich um `b = 11/30`. Die Tiefen ihrer beiden
Punkte sind 2 und 1. In beiden Armen sind die beiden anfänglichen
und nachfolgenden horizontalen Koordinaten gleich. Die signierten
Verschiebungen sind `−11/60` und `−11/30`. Ihr Betragsverhältnis ist
genau zwei. Für einen vorgegebenen positiven Querweg konstruiert der
allgemeine Satz zu jeder zulässigen Drehprojektion eine positive Tiefe
mit denselben beiden horizontalen Bildkoordinaten.
[Lean-Modul](../lean/Research/Perception/YawAmbiguity.lean)

## Einordnung für Bewegungssignale

Zwei Verschiebungsbeträge können zwei Bewegungsbereiche im Bild kennzeichnen.
Bei gleichen Zeitabständen sind sie auch vergleichbare Bildgeschwindigkeiten.
Die Zuordnung dieser Bereiche zu Tiefen benötigt zusätzliche Evidenz über
die Kamerabewegung, etwa bekannte seitliche Translation oder eine gesondert
überprüfte Nutzung der Aktionskopie. Der Gegenbeweis mit Verhältnis zwei
gilt für seine explizit angegebene Apertur. Seine Zahlen sind keine
Vorhersage für ein engeres Sichtfeld oder ein bestimmtes Rezeptorraster.
Das reduzierte Modell erfasst gemeinsame horizontale Punktlagen. Weitere
Bildmerkmale, vertikale Koordinaten, die Überdeckung ausgedehnter Objekte
und der Erwerb der kamerabezogenen Unterscheidung im Gewebe bleiben
separate Fragen. [Retinaler Vergleich und Grenzen am Bildrand](Baby1RetinalOffset.md)

Die [Modelltests](../validation/CheckYawAmbiguity.lean) prüfen unterschiedliche
Beträge in einer engeren Apertur, die Tiefenunabhängigkeit bei festem
Strahl, einen ungültigen Projektionschart und das Betragsverhältnis zwei.
