# Baby-1 · Gerichtete sensorische Rückkehr

## Beobachtung aus dem Leseraum

In der nachträglichen Diagnose führten 253 von 477 sichtbaren Änderungen mit lokaler
Reserve zum Ausgangspunkt der vorherigen sichtbaren Änderung zurück, 196 davon bei der
unmittelbar nächsten Gelegenheit. Bei gleichverteilter Wahl waren es 172 von 477 und
115. In 63 Rückkehrsituationen war eine ungehemmte Route zu einer bisher ungesehenen
Ansicht verfügbar. In 117 gab es keine andere ungehemmte wirksame Route. [Versuchsbericht und Rohdaten](https://github.com/SirGator/NERVA_Modell/blob/8556015261b32b6e0a7cf117ee77065a3cddda49/research/action_effect/affordance_protection/README.md)

Bei allen 40 in beiden Richtungen vermessenen gerichteten Übergängen stimmten die
Rezeptorpulse beim Rückweg mit umgekehrtem Vorzeichen an denselben Adressen und Zeiten
überein. Für 58 Fortsetzungen in eine dritte Ansicht betrug der Jaccard-Überlapp mit
dem umgepolten Vorgängersignal im Median 0,116 und maximal 0,5. Diese Beobachtung gilt
für die aufgezeichnete Transduktion und die untersuchten Ansichten. [Sensordiagnose](https://github.com/SirGator/NERVA_Modell/blob/8556015261b32b6e0a7cf117ee77065a3cddda49/research/action_effect/affordance_protection/README.md#nachträgliche-diagnose-der-zustandswege)

## Formales Modell

Sei `encode` eine Abbildung vom Umweltzustand in eine additive kommutative Gruppe.
Die gerichtete Differenz ist `δ(x,y) = encode(y) − encode(x)`. Für einen gemeinsamen
mittleren Zustand `c` gilt `−δ(p,c) = δ(c,n)` genau dann, wenn
`encode(n) = encode(p)`. Bei einer injektiven Abbildung folgt daraus `n = p`.
Bei einer additiven Projektion gilt dieselbe Äquivalenz, wenn die Projektion auf die
Rohdifferenzen wirkt. Damit ist das Modell an die
[verlustfreie Rekonstruktion aus vollständigen Differenzen](../lean/Research/Perception/InformationPreservation.lean)
anschließbar. [Lean-Modul](../lean/Research/ActionChoice/DirectedReturn.lean)

| Satz | Annahme und Reichweite |
| --- | --- |
| `projected_return_iff` | Beide vollständigen signierten Differenzen nutzen dasselbe Bezugssystem, die gleichen Merkmalskoordinaten und denselben mittleren Zustand. |
| `exact_return_iff` | Eine injektive Abbildung liefert die Gleichheit der Endpunkte. Für einen konkreten Test genügt kollisionsfreie Kodierung unter den verglichenen Endpunkten. |
| `projected_return_collision` | Die Projektion auf die erste Koordinate erfasst `(0,0) → (1,0) → (0,1)` exakt als Inverse. Die Endpunkte unterscheiden sich in der zweiten Koordinate. |
| `unaligned_return_iff` | Bei verschiedenem aufgezeichnetem Endpunkt und Vorhersageursprung entspricht die erlaubte Endpunktabweichung genau dem Offset zwischen diesen beiden mittleren Codes. |
| `additive_projection_iff` | Die Abbildung auf Rohdifferenzen muss mit der Subtraktion verträglich sein. Ein beliebiger Schwellen- oder Latenzencoder braucht dafür einen eigenen Nachweis. |
| `only_wait_without_alternative` | Kann jede Handlung nur zurückführen oder denselben Zustand fortsetzen, führt der Ausschluss des direkten Rückwegs ausschließlich zu Stillstand. |

Die [Modelltests](../validation/CheckDirectedReturn.lean) decken zusätzlich gegenläufige
Vorzeichen bei ungleichen Beträgen, verschiedene Bezugspunkte und eine Rückkehr nach
drei Schritten ohne unmittelbare Kehrtwende ab. Der direkte Rückkehrtest allein
erfasst damit keine allgemeine Neuheit.

## Offene empirische Prüfung

Für einen neuronalen Test sind vor der Motoraktion erzeugte Vorhersagen der signierten
Effekte pro Kandidat nötig. Sie müssen mit denselben Adressen, Zeitbezügen und
Einheiten wie das vorherige Sensorsignal vergleichbar sein. Ein Einsatz des
Kriteriums kann Rückkehr auf der Ebene des beobachteten Codes markieren. Ob das
Gewebe die nötigen Vorhersagen erwirbt und unter neuen Darstellungen oder unsichtbaren
Zustandsunterschieden brauchbare Alternativen erkennt, bleibt empirisch offen.
Ein Vergleich sollte Rückkehr bei verfügbarer Alternative von Rückkehr aus einer
Sackgasse trennen. [Lokaler Wirkungsschutz](Baby1EffectProtection.md)
