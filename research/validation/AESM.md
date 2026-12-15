# AESM · Abgleich der Modelle und Versuche aus LR-0077

[Untersuchung](../investigations/LR-0077.md) · [Lean-Import](../lean/Research/AESM.lean) · [Zahlenprüfungen](CheckAESM.lean) ·
[Ausführbare Zellmengen](ReplayAESM.lean) · [Tabellenprüfung](check_aesm.py) ·
[Wissenskarte](../KNOWLEDGE_MAP.md)

Alle Sätze liegen unter `Research.AESM`. Angegeben sind Voraussetzungen,
Schluss, Messbezug und Grenzen. Gegenfälle ohne eigenen Satznamen dienen
der Einordnung. Die Bibliothek behandelt endliche Mengen lebender
Kennungen, Zeit in ganzzahligen µs, Fenster zu 32 ms, dreidimensionale
Modellkoordinaten und abstrakte Ressourcenquanten. Die Rechenmodelle
verwenden natürliche oder reelle Zahlen ohne Überlauf. Die
Gleitkommaausführung und die Implementierung der Ereigniswarteschlange
sind keine Beweisgegenstände.

## [DynamicGeometry](../lean/Research/AESM/DynamicGeometry.lean) · Zustandsfamilie

| Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| `displacement`, `retained_radius` | Im euklidischen Raum ist die Abstandsänderung höchstens die Summe der beiden Ortsänderungen. Bei δ je Ende genügt eine Reserve von 2δ zum Radius. In der Bewegungsserie wären das ideal 0,02 Längeneinheiten bei δ = 0,01. Knappere Reserven können bei Bewegung in Gegenrichtung verloren gehen. |
| `displaced_not_deleted`, `endpoints_live` | Reine Versetzung ändert weder aktive Endpunkte noch die Positivität der Laufzeit. Entfernte Zellen dürfen keine aktiven Kontakte behalten. Die Amplitude kann sich durch die neue Distanz dennoch ändern. |

## [StructuralPlasticity](../lean/Research/AESM/StructuralPlasticity.lean) · Struktur

| Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| `turnover`, `local_capacity`, `local_turnover` | Nur lebende Kennungen entfernen und frische anlegen. Dann gilt alt + geboren = neu + entfernt, bei unveränderter Zielabbildung auch je Ziel. Die simultane Gradgrenze erlaubt genau die Zahl freier und durch Abbau frei werdender Plätze. Prüft Rust den Grad vor dem Abbau, kann eine strengere Grenze wirken. |
| `valid_after` | Bei festen Zelldaten und gültigem Ausgang bleibt der Graph gültig, wenn neue Endpunkte leben und neue Laufzeiten positiv sind. Ein gleichzeitiger Zelltod erfordert eine neue Prüfung. |
| `identical_count` | Ein aktiver Kontakt kann durch eine andere Kennung ersetzt werden. Die Zahl bleibt gleich, die Schnittmenge ist leer. Für Fernkontakte zusätzlich die Endpunkte prüfen. |

## [ConductionPlasticity](../lean/Research/AESM/ConductionPlasticity.lean) · Zeit

| Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| `delay_box`, `delay_step`, `gap_after`, `fixed_target` | Beim begrenzten Schritt auf einen festen zulässigen Zielwert bleibt die Laufzeit im Intervall und ändert sich höchstens um die Schrittweite. Die Restlücke ist nach n Schritten max(0, Anfangslücke − n·Schritt). Nur tatsächlich ausgeführte Anpassungen zählen. Wechselnde Ziele können eine Richtung umkehren. |
| `observed_step`, `target_equivalence` | Der lokale Vorschlag aus Ankunft und nächstem Postspike bleibt bei gültiger Laufzeit im Intervall und innerhalb der Schrittgrenze. Er entspricht dem Festzielschritt, falls die Ankunft zur aktuellen Verzögerung desselben Sendetermins gehört und die Differenz Postzeit minus Sendezeit zulässig ist. Der Pilot verwendet 100 µs, [1000, 3500] µs und zwei Bestätigungen. Bei älteren Paketen ist diese Zuordnung zu prüfen. |
| `frozen_packet`, `strictly_later` | Gleicher Graph zum Sendetermin und dieselbe Verstärkungsfunktion liefern identische Zielkennung, Ankunft und Amplitude. Positive Kontaktlaufzeit verlangt einen späteren Ankunftszeitpunkt. Die Auslieferung nach Löschung des Kontakts folgt daraus allein nicht. |
| `overtaking`, `bounded_overtaking` | Eine spätere Sendung überholt, wenn ihr Sendeabstand plus Laufzeit kleiner als die frühere Laufzeit ist. Selbst positive, beschränkte Laufzeiten erlauben dies. Das Gegenbeispiel ist ein Zeitmodell ohne die Refraktärbeschränkung des Piloten. |

## [ResourceDynamics](../lean/Research/AESM/ResourceDynamics.lean) · Vorräte

| Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| `affordable`, `store_box`, `accounting` | Ein Speicher mit Auffüllung und Deckel kann höchstens das Minimum von Kapazität und Bestand plus Zufluss ausgeben. Der Rest bleibt im Intervall. Der Überlauf ergänzt die verfügbare Menge zur ungekürzten Summe. Kredit oder unbeschränkte Kontrollen erfordern ein anderes Modell. |
| `balance`, `spending_limit` | Über n Fenster ergeben bezahlte Kosten, Endbestand und Überlauf den Anfangsbestand plus gesamten angebotenen Zufluss. Folglich sind die Zahlungen beschränkt. Gilt für ein einzelnes fortbestehendes Konto. |
| `partial_payment`, `optional_after`, `rejection_preserves` | Eine Pflichtforderung bezahlt höchstens den Bestand. Die Differenz ist Fehlbetrag. Eine positive optionale Zahlung nach der Pflicht passt genau bei gemeinsamer Deckung. Ihre Ablehnung lässt den Vorrat für kleinere Anträge frei. Ohne diese Prioritätsregel würde die Reihenfolge anders wirken. |
| `shared_reservoir`, `exchange`, `excluded_or_full` | Eine Übertragung als Minimum aus Quellbestand, lokalem Limit und freiem Platz wahrt Gesamtsumme und Empfängergrenze. Sie ist genau bei leerer Quelle, Null-Limit oder fehlendem Platz null. Endliche Quellen verteilen in Summe höchstens ihre Budgets. Keine Garantie gleichmäßiger Verteilung. |
| `global_not_local` | Ein leeres und ein volles Konto zeigen, dass Gesamtdeckung keine lokale Deckung erzwingt. Die Reihenfolge konkurrierender Empfänger kann relevant sein. |
| `population_balance` | Die ganzzahlige Fensterbilanz teleskopiert auch bei Zellwechsel, wenn interne Transfers in der Summe entfallen und Restmittel entfernter Zellen als Abgang zählen. Hier wird der bereits angenommene Zufluss gemessen. Doppelte Buchung des Überlaufs wäre falsch. |

## [WiringEconomy](../lean/Research/AESM/WiringEconomy.lean) · Signalkosten

| Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| `path_bill`, `rounded_triangle`, `direct_saving` | Eine Kante der gerundeten Länge l kostet im Vergleichsmodell 8+l beim Bau und 1+l je Wartung. Bei gleicher Fensterzahl H spart ein direkter Kontakt gegenüber zwei Kontakten über einen Zwischenpunkt durch die aufgerundete Dreiecksungleichung mindestens 8+H. Feste Längen, kein Umbau oder Verkehr. Eine gedämpfte direkte Ankunft kann funktional versagen. |
| `reversed_saving` | Bei gleicher summierter gerundeter Länge ist der direkte Weg teurer genau dann, wenn seine Mehrbelastung durch weitere Kosten 8+H übersteigt. Verschiedene Wartungsdauern sind nicht erfasst. |
| `break_even`, `costly_preferred` | Für positive vergleichbare Nenner entscheiden die Kreuzprodukte über Ertrag je Einheit. Ein Zahlenbeispiel zeigt einen höheren Ertrag je Einheit trotz höherer Kosten. Die Zufallsgraphen testen keine optimalen Routen. |

## [GrowthEfficiency](../lean/Research/AESM/GrowthEfficiency.lean) · Externe Auswertung

| Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| `new_disjoint`, `robust_subsets` | B verlangt vorherige Stille einschließlich der Prüfungen nach A. Neue A- und B-Mengen sind deshalb disjunkt. Robuste Mengen sind Teilmengen des jeweiligen Neuerwerbs. Ein bereits antwortender Ort kann trotz nützlicher Änderung herausfallen. |
| `joint_iff`, `recruitment_budget` | Das Minimum der robusten Zellzahlen ist positiv genau bei gemeinsamer Erfüllung. Sein Doppeltes ist höchstens die Zahl der geprüften Gründer. Stimmen die Identitäten der Proben nicht überein, ist der Vergleich ungültig. |
| `marginal_gain`, `demand_not_spent` | Für positive Ausgangs- und Endmasse steigt der Ertrag pro Masse genau bei überproportionalem Zuwachs. Bei Teildeckung kann die Bewertung je bezahlter und je angeforderter Einheit entgegengesetzt ausfallen. Die Wahl der externen Kennzahl beeinflusst keine lokalen Updates. |

## [PathSelfOrganization](../lean/Research/AESM/PathSelfOrganization.lean) · Entstehende Wege

| Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| `delayed_admission` | Bei freiem Platz und hinreichenden Mitteln genügen für einen einzelnen Kandidaten die noch fehlenden Bestätigungen. Unterbrechungen, Konkurrenz und Verfall können die Wartezeit verlängern. |
| `two_stage`, `closed_cut` | Eine zweite Kante muss erst bei der ersten Ankunft bestehen, um eine zweistufige nominale Route zu ermöglichen. Ein für alle Zeiten geschlossener Schnitt verhindert den Übergang. Der Weg ist keine Garantie für einen überschwelligen Strom. |
| `synchronizable`, `grid_obstruction` | Frei wählbare ganzzahlige Verzögerungen ermöglichen exakte Gleichzeitigkeit genau bis zur Breite des Intervalls. Bei einem festen Schrittgitter können abweichende Reste dies verhindern. Der Pilot darf den letzten Schritt verkürzen, daher ist die Gitterannahme separat zu prüfen. |
| `threshold_switch` | Bei zwei einzeln höchstens 0,6 starken Ladungen mit Summe ab eins unterdrückt eine Pause ab τ die Entladung, simultane Ankunft ermöglicht sie. Das isolierte Leckmodell aus LR-0075 schließt Hintergrundströme und weitere Pulse aus. |
| `parent_decay`, `long_gap_decay` | Bei exponentiellem Leck mit τ = 4000 µs beträgt der Restfaktor für Abstände ab 6000 µs höchstens 1/4 und ab 8000 µs höchstens 1/6. Bei variabler Verzögerung kann der Ankunftsabstand unter den Sendeabstand fallen. |
| `subthreshold_invariant`, `admissible_dose` | Für nichtnegative Restfaktoren bis q und Impulse bis w genügt eine Anfangsschranke 0 ≤ h < 1 mit qh+w ≤ h bis zum hypothetischen ersten Spike. Für q = 1/4 existiert eine solche Schranke genau bei 0 ≤ w < 3/4 unter der Prämisse w ≥ 0. Das Scheitern dieser Bedingung allein erzwingt keine Entladung. |
| `silent_child`, `long_gap_child` | Aus Ruhe bleibt das Potential bei jeder Ankunft höchstens 8/15 bei 0,4 und Abständen ab 6000 µs bzw. 24/25 bei 0,8 und Abständen ab 8000 µs. Der zweite Fall wurde nach Sichtung der Messdaten gewählt. Zusätzliche Eingänge, spontane Entladung oder vorzeitige Verstärkung können die Voraussetzungen verletzen. |

## [MemoryProtection](../lean/Research/AESM/MemoryProtection.lean) · Schutz und Erhalt

| Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| `first_eligible`, `lease_shields`, `countdown` | Frühester Abbauzeitpunkt im Fristenmodell ist das Maximum aus Schutzende und Ende der Inaktivitätsfrist. Ohne Erneuerung folgt auf 16 geschützte Fenster das erste ungeschützte. Maßgeblich ist der Zähler vor der Prüfung. Weitere ausstehende Ankünfte können einen Abbau verzögern. |
| `survives`, `protected_load` | Ohne jemalige Entfernung bleibt eine aktive Kennung erhalten. Geschützte und neue Kennungen zusammen müssen in die Kapazität passen. Eine Schutzregel kann die Menge möglicher Neuanlagen einschränken. |
| `lost_specificity` | Eine zusätzliche Antwort auf B kann die Selektivität für A auslöschen, obwohl alle Antworten auf A unverändert bleiben. Kontakt- oder Aktivitätserhalt allein genügt deshalb nicht. |

## [EnergeticStability](../lean/Research/AESM/EnergeticStability.lean) · Stabilität

| Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| `paid_mass`, `cumulative_events`, `deficit_horizon` | Positive, vollständig gezahlte Mindestkosten begrenzen die gleichzeitig unterhaltene Masse bzw. die Zahl von Ereignissen im Horizont. Ein dauerhafter Überschuss der Ausgaben um δ > 0 über den Zufluss ist höchstens Anfangsvorrat/δ Fenster finanzierbar. Der Pilot erlaubt elektrisch wirksame, teilweise ungedeckte Pflichtleistungen. |
| `saturated_step`, `recharge_cycle` | Bei konstanter bezahlbarer Ausgabe, ausreichender Erneuerung und passendem Anfang gibt es einen konstanten Vorrat. Bestandsabhängige Ausgaben können trotz Deckel zwischen null und eins pendeln. Keine Stabilitätsaussage über das Gewebe. |
| `renewable_unbounded` | Bei fortgesetzter Erneuerung kann ein Einheitsvorrat ohne Wartung unbegrenzt viele Ereignisse bezahlen. Der Deckel allein setzt keine lebenslange Wachstumsgrenze. |
| `founder_limit`, `combined_birth_limit` | Jede Geburt erhält einen eigenen lebenslangen Platz eines Gründers. Die Zahl der Geburten überschreitet weder Gründerzahl mal Plätze je Gründer noch die aus einem zulässigen Konto finanzierbare Zahl. Bei rückerstatteten Plätzen oder eigener Fortpflanzung der Töchter entfällt diese erste Schranke. |
