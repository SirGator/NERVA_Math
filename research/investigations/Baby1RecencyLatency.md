# Baby-1 · Motorpriorität bei wiederholter Wahl

Im veröffentlichten Vier-Port-Versuch im laufenden Blender-Gast
erreichten Links und Rechts bei allen 32 aktiven Entscheidungen
ein Quorum bei 19.161 bzw. 19.241 µs. Bei 22 Gelegenheiten gewann
Unten bei 19.001 µs, bei zehn gewann Oben bei 19.081 µs.
Die aktive und die unterbrochene Hemmung besuchten je drei von
25 Stellungen. Die gleichverteilte Kontrolle besuchte zehn.
Damit können Kandidaten wiederholt ein Quorum erreichen und
dennoch durch die zeitliche Rangfolge von der Ausführung ausgeschlossen
bleiben. [Vier-Port-Messung mit physischer Rückmeldung](https://github.com/SirGator/NERVA_Modell/blob/f57dd9a2f4dbd8ccaa49d850cf0d9228f0b0e6ff/research/action_effect/active_blender/debian_viewport/plane/live_choice/README.md)

## Benötigter Abstand und endliche Schranke

Im Modell erreicht der alte Anführer sein Quorum bei `a` und der
andere Kandidat bei `b`, jeweils in Mikrosekunden ab demselben
Fensterbeginn. Der alternative Kandidat gewinnt diesen
Zweiervergleich mit dem nötigen Vorsprung `m`, wenn
`b + m ≤ a + d` und sein Quorum noch im Entscheidungsfenster liegt.
Hier bezeichnet `d` die nur am alten Anführer wirksame
Verzögerung. Mit den gemessenen Basiszeiten und 50 µs
benötigtem Vorsprung müsste Links Unten um mindestens 210 µs und
Oben um mindestens 130 µs nach hinten rücken, falls beide
frühen Quoren sonst erhalten blieben. Rechts lag bereits 80 µs
hinter Links. Der Vergleich behandelt erhaltene und fehlende
Quoren als getrennte Fälle. Eine späte Stimme innerhalb desselben
43-ms-Fensters bleibt ein gültiger Kandidat.

Für den modellierten Mechanismus erhöht jede quittierte, im selben
Kontext wiederholte Aktion die verbleibende Verzögerung um einen
positiven Nettobetrag `g`, begrenzt auf eine Obergrenze `C`.
Bei einer oberen Schranke `G` für den Basisabstand und `R`
für die eigene Verzögerung des anderen Kandidaten genügt

```text
N = ceil((G + R + m) / g)
```

Bestätigungen, sofern `C ≥ G + R + m` und der andere Kandidat
im Fenster bleibt. Für `G = 160 µs`, `R = 0`,
`m = 50 µs` und `g = 60 µs` ergeben sich vier Bestätigungen.
Bei mehreren Alternativen garantiert der Satz nur die
gepaarte Rangordnung. Er setzt eine anhaltende untere
Zunahmeschranke für die wirksame Verzögerung voraus. Abklingen,
wechselnde Kontexte oder ein Wegfall von Quoren verlangen
eine neue Prüfung dieser Annahmen.

Ein einzelner gültiger Kandidat kann trotz Verzögerung weiterhin
gewählt werden, solange sein Quorum vor dem Ende des Fensters
liegt. Der Nachweis einer geänderten Priorität sollte deshalb
die tatsächlich rekrutierten Quoren und ihre Zeitpunkte getrennt
auswerten. [Vergleich von Antrieb und Aktivierungsschwelle](Baby1OpponentArbitration.md)

## Abwechslung mit begrenzter räumlicher Abdeckung

In einer überprüften Vier-Port-Konstruktion werden die gemessenen
Basiszeiten übernommen. Eine Verzögerung von 210 µs trifft nur
den zuletzt gewählten Port. Nach Unten gewinnt damit Oben, nach
Oben wieder Unten. Alle vier Quoren bleiben in jedem Fall innerhalb
des Fensters. In einem 5×5-Gitter führt diese Folge aus der Mitte
abwechselnd zu den Stellungen (2,2) und (2,1). Auch eine alternierende
Verfügbarkeit je eines senkrechten Ports kann diese Folge bei
unveränderten Verzögerungen erzeugen. Häufigere Wechsel und
größere räumliche Abdeckung sind deshalb getrennte Messgrößen.
[Bedingungen für eine neu erreichte Kamerastellung](Baby1CameraEndpoint.md)

Die [Lean-Sätze](../lean/Research/ActionChoice/RecencyLatency.lean) und
[Modelltests](../validation/CheckRecencyLatency.lean) belegen diese
bedingten Aussagen. Ob ein direkt im Gewebe entstehender Mechanismus
diese Zeitänderungen bei unveränderten Quoren erzeugt und dadurch
mehr Zustände erreicht, bleibt empirisch zu prüfen.
