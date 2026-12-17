# Baby-1 · Verdeckte Endpunkte der Kamerabewegung

Im veröffentlichten Blender-Versuch im Debian-Gast bestätigte die
Anwendung alle 192 Tastendrücke. Bei 55 quittierten Randanschlägen
blieben die Farbkörper stehen und der Änderungspfad stumm. Die aktive
Variante bewegte die Kamera bei 13 von 32 freien Entscheidungen,
eingefroren waren es 4 von 32 und bei gleichverteilter Wahl 24 von 32.
Der Bericht misst physische Stellung und Sensorantwort getrennt.
[Nativer Kameraversuch](https://github.com/SirGator/NERVA_Modell/blob/2cd0215ee832abef8ef904877118ce3acb46d64b/research/action_effect/active_blender/debian_viewport/native_choice/README.md)

## Gleiche Ansicht bei zwei verschiedenen Grenzen

Das Modell verwendet diskrete Kamerastellungen von 0 bis zu einer
festen oberen Grenze `L`. Die Einheit ist ein Kameraschritt.
Rechts führt von `p` nach `min(L, p + 1)`, Links nach `p − 1`
mit Untergrenze null. Die aktuelle Ansicht hängt von der Stellung ab.
Die obere Grenze kann sich zwischen den verglichenen Umwelten
unterscheiden, ohne die Ansicht an einer gemeinsamen Stellung zu ändern.

Mit Grenzen `L` und `L + 1` durchlaufen wiederholte Rechtsaktionen
ab null dieselben Stellungen bis einschließlich `L`. Beide Welten
haben bis dorthin dieselbe Geschichte aus gewählter Taste und sichtbarer
Wirkung. Erst die nächste Rechtsaktion trennt sie. Die aktuelle
Ansicht, dieselbe Taste und ein beliebig langer endlicher Verlauf
erfolgreicher Rechtsaktionen bestimmen daher die Wirksamkeit des
nächsten Schritts nicht allgemein. Der Beweis ergänzt das frühere
Modell über die Grenzen unvollständiger Erfahrung um eine explizite
physische Zustandsfolge. [Identifikation aus beobachteten Aktionen](Baby1ActionExposure.md)

## Aussagekraft einer quittierten Rückmeldung

Für den getesteten Rechtsweg ist ein unveränderter beobachteter
Zustand genau dann der obere Endpunkt, wenn die Aktion ausgeführt,
der Folgezustand gemeldet und der mögliche benachbarte Schritt
im beobachteten Code unterscheidbar ist. Eine fehlende Meldung liegt
außerhalb dieser Voraussetzung. Auch eine vollständig übermittelte
Ansicht kann Bewegung verdecken, wenn zwei Stellungen denselben
Code haben. Die Schlussfolgerung betrifft den Anschlag im aktuellen
Zustand. Eine metrische Position wird dafür nicht aus dem Bild gewonnen.
[Lokale Frist und Zustellung](Baby1SensoryTimeout.md)

Bei festem deterministischem Übergang und unverändertem vollständigem
Zustand bleibt eine bestätigte wirkungslose Aktion bei allen
Wiederholungen wirkungslos. Das liefert eine Bedingung, unter der das
System ihre erneute Auswahl lokal hemmen könnte. Eine spätere
Regeländerung kann dieselbe Taste an derselben sichtbaren Position
wieder wirksam machen. Auch zufällige Ausführung oder wechselnde
Umweltbedingungen brauchen eigene Evidenz. Das Modell schreibt
keine Hemmregel für das Gewebe vor.

## Bedingter Wechsel zu einem neuen Zustand

Liegen alle früher besuchten Stellungen bei oder über einer positiven
Untergrenze `F`, dann führt eine Folge von mehr als `L − F`
ausgeführten Linksaktionen vom oberen Anschlag zu einer Stellung
unterhalb dieser Grenze. Beliebig viele Rechtsaktionen lassen die
Kamera dagegen am Anschlag. Im Modelltest sind vom Anschlag 4 aus
zuvor nur 3 und 4 besucht. Der erste Linksschritt wiederholt 3.
Erst der zweite erreicht die neue Stellung 2.

Der Satz setzt die Verfügbarkeit, tatsächliche Wahl und deterministische
Ausführung der Folge voraus. In einem bereits vollständig besuchten
Raum oder bei wiederholtem Abbruch folgt kein Erkundungsgewinn. Ob die
neue Stellung eine unterscheidbare Ansicht liefert, hängt vom Sensor ab.
Neuronenbudgets, synaptische Konkurrenz und Wahrscheinlichkeiten
motorischer Wahl im integrierten Gewebe werden durch dieses Modell
nicht bestimmt. [Bedingte Abdeckung und Verfehlungsgrenzen](../lean/Research/LocalDynamics/Exploration.lean)

Die [Lean-Sätze](../lean/Research/ActionChoice/CameraEndpoint.lean)
und [Modelltests](../validation/CheckCameraEndpoint.lean) decken die
mehrdeutige Vorgeschichte, vollständig und unvollständig empfangene
Rückmeldungen, unveränderte Codes trotz Bewegung, wechselnde Grenzen
sowie eine neue Stellung nach zwei alternativen Schritten ab.
