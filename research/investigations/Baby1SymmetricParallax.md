# Baby-1 · Beidseitige Querparallaxe und Rotation

Unter kalibrierter seitlicher Bewegung bildet die Lochkamera denselben
ruhenden Punkt aus drei Positionen ab. Die Orientierung und Brennweite
bleiben fest. Der Mittelpunkt liegt bei `C`, die beiden äußeren
Kamerapositionen bei `C-b` und `C+b`. Die Tiefe `Z>0` wird entlang
der optischen Achse gemessen. Die Aussagen über zwei Bilder setzen
sichtbare, richtig zugeordnete Punkte voraus.

```text
u`C`     = f · (X − C) / Z
Δu(±b)   = ∓ f · b / Z
|Δu(b)|  = f · |b| / Z
u(C−b) − u`C+b` = 2 · f · b / Z
```

[Formales Modell](../lean/Research/Perception/SymmetricParallax.lean)

Bei gemeinsamem `f>0` und einer Bewegung ungleich null ist ein
größerer Verschiebungsbetrag genau dann ein Hinweis auf geringere
axiale Tiefe, wenn die genannte Kamerageometrie gilt. Die Umkehr der
Bewegung kehrt das Vorzeichen um und behält die Rangfolge der Beträge.
Das Verhältnis der symmetrischen Disparitäten zweier positiver Tiefen
ist das inverse Tiefenverhältnis. Werden Szene und seitliche
Kamerabewegung gemeinsam positiv skaliert, bleiben beide äußeren Bilder
im Modell gleich. Für absolute Tiefen ist daher ein äußerer
Längenmaßstab erforderlich.

Bei festem Kameraursprung und einer zulässigen horizontalen Drehung
bestimmt der Anfangsstrahl die horizontale Dreierbeobachtung aus
Mittelbild und beiden Drehrichtungen. Die Tiefe entlang dieses Strahls
darf unabhängig verändert werden. Das Modell trägt die vordere
Winkelkarte und die horizontale Apertur ausdrücklich mit. Eine
unzulässige Karte liefert keine Beobachtung. Bei spiegelbildlichen
Anfangsstrahlen ist zudem die Differenz der zwei Yaw-Projektionen
gleich. Ohne Bewegung ist die Verschiebung null. Diese Fälle
begrenzen, wann Bildbewegung Tiefenordnung bestimmt.
[Gegenbeispiel zur unbekannten Bewegungsart](Baby1YawAmbiguity.md)

## Konkreter Aufbau und Messfehler

Der Modelltest verwendet die Anfangsstrahlen `X/Z = ±9/50` und die
Tiefen 4 und 8. Beide Zuordnungen liefern dieselben anfänglichen
horizontalen Punktlagen. Ein Schritt um `±1/4` erzeugt normierte
Verschiebungsbeträge `1/16` und `1/32`. Der Vergleich der beiden
äußeren Ansichten verdoppelt sie zu `1/8` und `1/16`. Vertauschte
Tiefen vertauschen die Beträge an den beiden Strahlen. Die zwei
reinen Drehungen mit Tangenten `±1/24` erhalten dagegen die
entsprechenden geordneten Beobachtungsdreier beim Tiefentausch.
[Konkrete Lean-Prüfungen](../validation/CheckSymmetricParallax.lean)

Eine aus zwei horizontalen Koordinaten berechnete Disparität kann
um höchstens `2ε` abweichen, wenn jede Eingangskoordinate einen
absoluten Fehler von höchstens `ε` hat. Sind vier Koordinaten
betroffen, bleibt die Reihenfolge der beiden Disparitäten bei
einem wahren Vorsprung größer als `4ε` erhalten. Für die
normierten Werte `1/8` und `1/16` ist etwa die im Modelltest
verwendete Einzelschranke `ε = 1/100` hinreichend.

## Bezug zur Blender-Aufnahme

Die Aufnahme `research/action_effect/active_blender/debian_viewport/parallax/results/observations.json.gz`
in NERVA_Modell verwendet zwei texturierte, frontal ausgerichtete
Flächen mit den oben gewählten Strahlen und Tiefen. Die reale Seitenlänge
wurde proportional zur Tiefe skaliert. Alle **4/4** zentralen Startbilder
waren bytegleich. Die phasischen Impulse stimmten in **32/32** bewegten
und **48/48** stationären Schritten mit der physischen Änderung
beziehungsweise mit Stillstand überein. Bei reiner Drehung waren die
Bildpaare beider Tiefenanordnungen in **20/20** gepaarten Gelegenheiten
RGB-exakt. Das schließt die Warte- und Bewegungsfenster der Drehserien ein.
[Blender-Protokoll und Messdaten](https://github.com/SirGator/NERVA_Modell/blob/596b18a2e574b1611458ad2de78383eac0762c75/research/action_effect/active_blender/debian_viewport/parallax/README.md)

| Kamerabewegung | Tiefenanordnung | Mittlerer Betrag nah / fern |
| --- | --- | --- |
| Translation | Nah links | 55,04 / 27,64 px |
| Translation | Nah rechts | 55,32 / 27,54 px |
| Drehung | Nah links | 38,31 / 38,46 px |
| Drehung | Nah rechts | 38,46 / 38,31 px |

Bei der über die Startpunkte kalibrierten Brennweite von etwa 882,64 px
erwartet das Punktmodell rund 55,17 px in Tiefe 4 und 27,58 px in Tiefe 8
pro Querschritt. Die Werte der Tabelle stammen aus gemessenen
Objektschwerpunkten. Die Punktgeometrie liefert Erwartungen für
korrespondierende Merkmale, während Bildgleichheit und tatsächlich
sichtbare Bewegung Befunde der Aufnahme sind. Die Lean-Fehlerschranke
ist eine Annahme über einzelne Bildkoordinaten, die getrennt von
beobachteten Verschiebungsfehlern zu prüfen ist.

NERVA erhält die sensorischen Signale der Aufnahmen. Die vorgegebenen
Kameraposen und Tiefen dienen der externen Kalibrierung und Auswertung.
Ob das Gewebe Bewegung selbst korrekt zuordnet, den Tiefentausch
abruft oder die Rangfolge auf unbekannte Bilder überträgt, ist ein
eigener experimenteller Nachweis.

## Prüfung

```bash
lake build Research.Perception.SymmetricParallax
lake env lean -DwarningAsError=true research/validation/CheckSymmetricParallax.lean
```
