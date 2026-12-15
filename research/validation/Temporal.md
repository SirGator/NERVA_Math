# Zeit und Neuerwerb · Abgleich aller Sätze aus LR-0075

[Bericht](../investigations/LR-0075.md) · [Lean-Import](../lean/Research/Temporal.lean) ·
[Zahlenprüfungen](CheckTemporal.lean) · [Wissenskarte](../KNOWLEDGE_MAP.md)

Die Sätze gelten unter dem Präfix `Research.Temporal`. Jede Zeile benennt
die Bedingungen für alle darin genannten Sätze. Die Aussagen über endliche
Mengen gelten für feste Fallidentitäten. Die Zeit hat die Einheit µs.
Membranpotential und Ladung verwenden die Modellschwelle eins als Bezug.
Ein Modellbeweis ersetzt keine Prüfung von Ereignisreihenfolge,
Rundungsfehlern, Restströmen oder Zustandskopien im Rust-System.

## [Access](../lean/Research/Temporal/Access.lean) · E09b

| Sätze | Bedingung und Folgerung | Messung und Grenze |
|---|---|---|
| `hop_bound`, `before_image` | Die induktive Ankunft aus LR-0074 liefert eine Route mit n·d ≤ t für die Mindestlaufzeit d. Vor L bleiben bei d > 0 höchstens ⌊(L−1)/d⌋ Kanten auf dieser Route. | Ab Kopie gerechnet. Die statische Kantenvereinigung erlaubt auch zeitlich unpassende Wege. Ein vorhandener Weg garantiert keine Entladung. |
| `after_direct_cut` | Liegt das Ziel außerhalb der Quelle und sind alle direkten Wege unterbrochen, erreicht es vor 2d keine solche Ankunft. | Der vollständige Eingriff muss auch bereits geplante Ankünfte abdecken. Ein unabhängiger Reststrom kann die Zelle dennoch erregen. |
| `newly_visible` | Nach früher Stille erfordert Sichtbarkeit im breiteren Fenster genau einen oder mehrere Spikes im hinzugekommenen Teil. | Beide Messungen an derselben Folge. Andere Lernzeiten können schon den gemeinsamen Abschnitt verändern. |
| `image_blocked` | Für t ≥ d und L < d + Sperrdauer liegt L vor dem Sperrende t + Sperrdauer. | Nur für einen tatsächlich frühen Spike t < L derselben Zelle. Am exakten Sperrende entfällt die strikte Ungleichung. |

## [Integration](../lean/Research/Temporal/Integration.lean) · E09b bis E09d

| Sätze | Bedingung und Folgerung | Messung und Grenze |
|---|---|---|
| `shorter_gap`, `slower_leak` | Bei exponentiellem Leck und positiver erster Anregung erhöht kürzere Pause oder größere positive Zeitkonstante bei positiver Pause die Restanregung. | E09c, E09d. Bei Hemmung kann sich die Richtung umkehren. |
| `integration_radius` | Für a > 0, b < θ und τ > 0 erreicht a·exp(−g/τ)+b die Schwelle genau bei g ≤ −τ log((θ−b)/a). | E09c, E09d. Für die Interpretation als zweiter Spikeversuch muss auch a < θ gelten. Bei negativem Radius gibt es keine zulässige nichtnegative Pause. |
| `ordered_spikes` | Für 0 < a < b, τ > 0 und positive Pause existiert eine Schwelle oberhalb beider Einzelpotenziale, die nur die Reihenfolge a,b zulässt. | E09c als Alternativerklärung. Die Existenz einer Schwelle belegt keine erfahrungsabhängige Änderung. Gleiche Impulse allein unterscheiden sich so nicht. |
| `coincidence_floor` | Bei endlicher additiver Summe und oberer Einzelgrenze w ist Restpotential + Kontaktzahl·w ≥ θ notwendig. | E09b. Hemmung und Dämpfung können eine mögliche Koinzidenz verhindern. Schwellenanpassung und vorherige Anregung separat messen. |
| `background_assist` | Die gleichzeitige Ladung ab 0,91 genügt mit 0,2 nach 200 µs und τ = 4000 für Schwelle eins. | E09c. Ohne vorherigen Reset. Ein späterer Puls kann die Lerngelegenheit verfehlen. |
| `internal_selectivity` | Bei Einzelwerten höchstens 0,6 und Summe ab eins reicht Gleichzeitigkeit zum Feuern, eine Pause von τ dagegen nicht. | E09c. Die unterschiedliche Laufzeit erzeugt den Pauseunterschied. Bei höheren Gewichten könnte auch die gestreckte Folge feuern. |

## [Plasticity](../lean/Research/Temporal/Plasticity.lean) · E09b und E09c

| Sätze | Bedingung und Folgerung | Messung und Grenze |
|---|---|---|
| `pair_band`, `possible_depth` | Für strikt frühe Ankunft a und Breite W gilt 0 < L−a < W. Für positive gleiche Laufzeit d passt eine positive Kettentiefe genau dann, wenn bereits die letzte strikt frühe nominelle Tiefe positiv ist und passt. | E09b. Kein Warten auf Zwischenzellen. Gleichzeitige Paare liegen außerhalb dieser Definition, obwohl Rust sie berücksichtigen kann. |
| `new_crossing` | Unterhalb der Schwelle führt ein isolierter gekappter Zuwachs genau mit zulässigem frühen Paar, hinreichender Kappe und hinreichender Schrittweite zum Übertritt. | Ein Kontakt im reduzierten Modell. Depression oder weitere Beiträge ändern die Bedingung. |
| `accumulation`, `reaches_by` | Oberer Schritt begrenzt das Gewicht nach n Schritten linear. Ein Mindestzuwachs bis zur Schwelle genügt bei monotoner Spur und ausreichendem Budget zum Erreichen. | E09b und E09c. Es zählen wirksame Updates, nicht abgelaufene Fenster. Ohne Monotonie kann der Kontakt wieder unter die Schwelle fallen. |
| `acquired_selectivity` | Zwei Gewichte je in [0,455, 0,485], Schritt je höchstens 0,0051. Die Summe fällt nie und steigt unter eins um mindestens 0,009 je Schritt. Nach 16 Schritten feuert die vormals stille Zelle nur bei Gleichzeitigkeit gegenüber der Pause 4000 bei τ = 4000. | E09c. [Nachrechnung](check_e09c.py) prüft 16 Schritte pro wirksamem Block. Für die formale unendliche Folge kann man den letzten Wert konstant fortsetzen. Keine Aussage über andere Blöcke, negative Schritte oder selbstorganisierte Laufzeiten. |

## [Acquisition](../lean/Research/Temporal/Acquisition.lean) · E09b und E09c

| Sätze | Bedingung und Folgerung | Messung und Grenze |
|---|---|---|
| `undefined_iff`, `retained_new`, `survival_bounds` | Bei festen Fällen P, Erfolgen vorab V, danach A und später B sind neue erhaltene Treffer (A ∩ B) ∖ V. Für n = # (A ∖ V) liegt ihre Zahl zwischen max(0,n+#B−#P) und min(n,#B). Die Quote ist genau bei A ⊆ V undefiniert. | Treffer je Identität. Unterschiedliche Falluniversen oder fehlende spätere Messungen erfordern eine andere Definition. |
| `paired_excess` | Die Differenz zweier Erfolgszahlen entspricht der Differenz ihrer exklusiven Treffermengen. | Bei gleicher Fallbasis. Ein Überschuss allein identifiziert keine Wirkrichtung im Graphen. |
| `equal_totals_different_acquisition`, `marginal_only` | Zwei Fälle reichen für gleiche Gesamtzahl bei unterschiedlichem Neuerwerb sowie für zwei halbe Erfolgsquoten bei leerem gemeinsamen Erfolg. | Formale Gegenbeispiele. Erwerb, Erhalt und Neulernen auf derselben Einheit prüfen. |
