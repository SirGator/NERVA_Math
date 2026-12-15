# NSCRD · Lean und Messgrößen zu LR-0074

[Untersuchung](../investigations/LR-0074.md) · [Import](../lean/Research/Scaling.lean) ·
[Parameterprüfungen](CheckScaling.lean) · [Katalog](../KNOWLEDGE_MAP.md)

Alle folgenden Namen sind **bewiesene Sätze** unter dem Präfix
`Research.Scaling`. Pro Tabellenzeile gelten die angegebenen Voraussetzungen,
Messbezüge und Grenzen für alle genannten Sätze. Die letzte Spalte enthält
auch illustrative Gegenfälle. Nur mit einem Satznamen bezeichnete Gegenfälle
werden hier als formale Gegenbeispiele beansprucht. Die Messbezüge sind
Abgleichvorschriften. Ein Beweis der Übereinstimmung von Rust mit diesen
Modellen steht aus.

## L01–L03 · Ressourcen und Eingang

| Modul und Sätze | Prämisse und Schluss | Versuch und Einheit | Gegenfall und offene Übertragung |
|---|---|---|---|
| Foundations · `tighter` | Komponentenweise Ordnung der vier Kosten und fünf Leistungskriterien macht die Zulassung transitiv. Retention wird nach unten beschränkt. | E06, E12 · Zellen, Kontakte, Bytes, µs, Anteile | Bei Wechsel der Kriterienrichtung kann niedrigere Retention zulässig werden. Keine Statistik über wahre Erfolgsraten. |
| Feasibility · `minimum_iff`, `empty_no_minimum` | Genau nichtleere Mengen natürlicher Größen haben ein kleinstes Element. | E06 · N | Positive reelle Zahlen haben kein Minimum. Eine erfolglose Stichprobe schließt ungetestete Größen nicht aus. |
| Feasibility · `restrict_family`, `minimum_order` | Verschärfung bei gleicher Familie ergibt eine Teilmenge. Existieren beide Minima, sinkt das neue nicht. | E06 · N, Zulassung | Durch Wechsel des Layouts könnte ein kleineres Netz hinzukommen. Keine Monotonie der Erfolgsraten. |
| Feasibility · `frontier_exists` | Nichtleere endliche Kostenmengen haben einen nicht dominierten Punkt. Die Hilfssumme zeigt Existenz. | E02 · Zellen, Kontakte, Bytes, µs | Zwei unvergleichbare Punkte können beide minimal sein. Keine Gewichtung für das Experiment. |
| ReceptorInformation · `frame_count` | Freie endliche Pegeltupel besitzen 2^(bR) Kombinationen. | E01 · Adressen, Bits | Bei Grauwertkopien sind viele RGB-Tupel unerreichbar. Keine Entropieschätzung. |
| ReceptorInformation · `frames_recover`, `frames_offset` | Startwert und exakte signierte Differenzen rekonstruieren jede Abtastung. Gleiche Differenzen entsprechen konstanten Offsets je Adresse. | E00, E10 · 8-Bit-Pegel | Die konstanten Folgen 0 und 1 haben gleiche Änderungen. Zwischenzeitliche Ereignisse bleiben offen. |
| ReceptorInformation · `delta_count`, `bounded_changes` | Trägergröße j bis A, Adressmenge und j geordnete von q möglichen Änderungen ergeben die Summe von choose(R,j)·q^j. Injektive Beschreibung beschränkt die Fallzahl. | E01 · R, A, Änderungsfälle | Mehrere Ausgangsbilder können dieselbe Beschreibung haben. Nicht jede Änderung liegt im Pegelbereich. |
| Coverage · `counted`, `heterogeneous`, `direct` | Jede Kantenidentität zählt je einmal an beiden Enden. Bedarfs- und Kapazitätssummen begrenzen S, uniform Pk ≤ S ≤ Nd. | E01–03 · Adressen oder Orte, Kontaktinzidenzen | Zwei parallele Kontakte sind eine Zielidentität. Verschiedene Zählweisen verletzen die Prämisse. |
| Coverage · `target_floor` | Unter den vorigen Bedingungen und d > 0 gilt N ≥ ⌈Pk/d⌉. | E03 · Zellen | Bei d=0 und positivem Bedarf gibt es keine direkte Versorgung. Aus der Zahl folgt keine Trennbarkeit. |
| Coverage · `multiplex` | Erfüllter Bedarf Ak und maximal Nd Nutzungen pro Zeitschritt geben Ak ≤ Schritte·Nd. | E04 · Übertragungen je Fenster | Wiederverwendung desselben Kontakts widerlegt das Gleichsetzen mit anatomischem Grad. Scheduling offen. |

## L04–L06 · Unterscheidbarkeit

| Modul und Sätze | Prämisse und Schluss | Versuch und Einheit | Gegenfall und offene Übertragung |
|---|---|---|---|
| DiscreteCapacity · `binary_count`, `binary_floor` | Ein Bit pro Zelle ergibt 2^N Worte. Injektive Trennung verlangt N ≥ clog₂(M). | E02 · Klassen, Zellen | Analoge Ausgänge können mehr Werte tragen. Die Dynamik muss diese Codes erst erreichen. |
| DiscreteCapacity · `mem_sparse`, `sparse_count`, `sparse_floor` | Höchstens A aktive Zellen charakterisieren die Vereinigung der Größenklassen. Ihre Kardinalität beschränkt injektiv trennbare Fälle durch die Binomialsumme. | E05 · rekrutierte Zellen, Codes | Ein Mittelwert ≤ A schließt einzelne größere Träger nicht aus. Keine stationäre Verteilung vorausgesetzt. |
| TemporalCapacity · `raster_count`, `onset_count` | B binäre Zeitabschnitte ergeben 2^(NB) Raster, alleinige Erstankunft mit Stille ergibt (B+1)^N. | E04 · B pro 12 ms | Bei B=0 bleibt ein Wort. Die Zeitablesung der ersten Entladung verwirft weitere Entladungen. |
| TemporalCapacity · `refractory_strict`, `same_count` | Bei B ≥ 2 schließt das Nachbarschaftsverbot mindestens ein Wort aus. 10 und 01 haben gleiche Anzahl. | E04 · Abschnitte, Spikes | Bei einem Abschnitt ist die Beschränkung leer. Die reale Sperrzeit muss zur jeweiligen Binbreite passen. |
| RobustCapacity · `flip_set`, `corrects`, `packing` | Einmaliges Kippen einer Bitmenge bestimmt die Fehlermenge genau. Abstand > 2t sichert eindeutige Dekodierung im Radius t und erzwingt M·Σ choose(N,j) ≤ 2^N für j ≤ t. | E03, E04 · Hamming-Bits | 00 und 11 erlauben beide 01 bei Radius eins. Die gemessene Kosinuswahl implementiert keine garantierte Hamming-Korrektur. |
| RobustCapacity · `additive_unique` | Zwei reelle Werte mit Abstand > 2ε vertragen keine gemeinsame Beobachtung im Radius ε. | E05 · Amplitudeneinheit | Beim halben Abstand ist der Mittelpunkt mehrdeutig. Keine Schranke für Bildrauschen. |
| Projection · `collision` | Bei gleichem Zustand, gleichen projizierten Werten und gleicher deterministischer Fortsetzung stimmen Ausgaben überein. | E00, E01 · Stromvektor, Zustandsfingerabdruck | Verschiedene Verzögerungswarteschlangen können trotz gleichem Strom andere Ergebnisse liefern. Hashgleichheit ist nur Diagnostik. |
| Projection · `rank_limit`, `injective_axes` | Lineare reelle Abbildung hat Rang ≤ min(R,N), volle Injektivität fordert R ≤ N. | E03 · unabhängige reelle Achsen | `Research.Scaling.Counterexamples.discrete_compression` kodiert zwei Bits in einer Zahl. Die Rezeptorregel ist nichtlinear. |
| Projection · `tied_targets`, `invariant_sum`, `position_loss` | Gleiche Gruppen erhalten dasselbe Ziel. Permutierte Antworten bewahren die Summe. Eine echte Bewegung zerstört dadurch Injektivität. | E01, E03, E10 · Adressen und Zielströme | Getrennt gelernte Gewichte brechen Symmetrie. Eine Aufgabe mit benötigtem Ort kann durch Pooling scheitern. |
| Counterexamples · `sampling_alias`, `conservative_merge` | Ein Ereignis zwischen geraden Abtastungen bleibt unsichtbar. Gleiche Summe erlaubt verschiedene geordnete Paare. | E00, E01 · Zeitschritte, Ladung | Vollständige Folgen bzw. getrennte Komponenten lösen diese konkreten Mehrdeutigkeiten. Keine Rekonstruktion aus einer Stromsumme. |
| Counterexamples · `discrete_compression`, `nonmonotone_size` | Zwei binäre Achsen passen injektiv in vier Werte. Eine zulässige Größenmenge kann 512 und 2048 enthalten und 1024 ausschließen. | E02, E06 · Achsen, N | Volle Linearität auf ℝ² oder explizit aufwärts abgeschlossene Mengen ändern die Voraussetzungen. Keine gemessene Lücke behauptet. |

## L07–L10 · Dynamik und räumliche Abhängigkeit

| Modul und Sätze | Prämisse und Schluss | Versuch und Einheit | Gegenfall und offene Übertragung |
|---|---|---|---|
| GraphCuts · `bit_cut` | Faktorisiert die ganze Auslese durch c Bits, trennt sie injektiv höchstens 2^c Fälle. | E08 · Bits im Fenster | Nebenkanal oder verschiedene Startzustände können die Grenze umgehen. Ein realer Schnitt hat hier keine gemessene Bitrate. |
| GraphCuts · `degree_limit`, `simple_limit` | Beschränkter Eingangsgrad erzwingt S ≤ Nd. Eindeutige Paare ohne Schleifen geben S ≤ N(N−1). | E02, E03 · Kontakte | Mehrfachkanten und Selbstkontakte entfallen nur im zweiten Modell. |
| Locality · `causal_arrival`, `delay_floor`, `no_path` | Lokale Differenz nur durch Vorgänger oder eigene Vergangenheit, positive Laufzeiten. Jede Differenz braucht rechtzeitigen Pfad. Jedes verträgliche Distanzpotential begrenzt die Ankunft nach unten. Abgeschlossene Menge schließt Außenwirkung aus. | E04, E08 · µs ab Impuls | Gemeinsames neues Fremdsignal verletzt die Kopplung der Läufe. Ein existierender Pfad kann unterschwellig bleiben. |
| Activity · `full_recruitment`, `sparse_separation` | Durchgehende Vollrekrutierung liefert auf nichtleerer Menge einen Code. Einzelzellmuster trennen N Fälle. | E05 · aktive Zellen | Die Versuchsschwelle 90 % ist schwächer als 100 %. Zeitfolgen können immer noch verschieden sein. |
| Activity · `threshold_interval`, `threshold_fixed` | Geordnete Klemmschranken begrenzen das Update. Sollwert und gültige Ausgangsschwelle geben einen Fixpunkt des einzelnen Updates. | E05 · Schwellenwert | Start außerhalb des Intervalls wird verschoben. Keine Konvergenz für den geschlossenen Kreis. |
| Redundancy · `copies`, `synchronized` | Positive Wiederholung erhält die Zahl der Codes. Synchrone Kopien eines Bits ergeben höchstens zwei Wörter. | E05 · distinkte Codes | Null Kopien verlieren die Unterscheidung, unabhängige Bits können mehr ausdrücken. |
| RegionalMass · `partition_total`, `vertex_total` | Normierte Gewichte pro Zelle erhalten jede gewichtete Summe, insbesondere N. | E07 · Zelläquivalente, Aktivitätsspur | Zweimal Gewicht eins zählt doppelt. Ein Ortsmaximum belegt keine Funktion. |
| RegionalMass · `flow_total`, `edge_total` | Produkte normierter Endpunktgewichte erhalten beliebige gerichtete Kantensummen und somit S. | E07, E08 · Kontakte, µs, Gewichte | Weglassen eines Endpunkts aus der Partition verliert Masse. Transferleistung bleibt offen. |
| RegionalCoupling · `shared_capacity`, `serial_bound`, `separate_fails_joint` | Gemeinsame Zuteilung beschränkt die Summe. Serieller Durchsatz liegt unter beiden Kapazitäten. Zweimal 2 passt einzeln in 3 und gemeinsam nicht. | E07, E08 · gleichartige Einheiten je Fenster | Parallele Umgehungspfade ändern das serielle Modell. Keine direkte Umrechnung von Synapsen in Bits. |
| RegionalCoupling · `isolated_minimum`, `compensation_can_fail`, `no_single_ratio` | Bei fixiertem Rest ist ein existierendes Minimum eindeutig. Eine Einzelpunktmenge verhindert Kompensation. Multiplikativer Bedarf bei zwei Lasten ist durch Sehmasse allein unbestimmt. | E07 · fünf Massen, Last | Bei festgehaltener Last ist ein Verhältnis möglich. Keine Existenz für kontinuierliche offene Zulässigkeitsmengen. |
| Feedback · `geometric`, `decay` | Einheitliche skalare Vergleichsschranke liefert geometrische Hülle. Bei nichtnegativem Abstand und Faktor in [0,1) folgt Abklingen. | E08 · Zustandsabstand je Schritt | Faktor eins erlaubt konstanten Abstand. Keine Kontraktionskonstante für das Spikegewebe geschätzt. |
| Feedback · `no_inversion`, `cut_effect` | Gemeinsamer positiver Gain erhält Rang. Entfernung eines einzelnen additiven Terms wirkt genau bei von null verschiedenen Faktoren. | E08 · Rang, Strom | Unterschiedliche Faktoren erlauben Umkehr. Nachgeschaltete Schwellen können Stromänderungen verdecken. Siehe auch LR-0073 zur konkreten Gain-Regel. |

## L11–L13 · Entwicklung und Prognose

| Modul und Sätze | Prämisse und Schluss | Versuch und Einheit | Gegenfall und offene Übertragung |
|---|---|---|---|
| Consolidation · `retention`, `overwrite` | Gemeinsame Grundmenge gibt die Grenzen max(0,a+b−P) und min(a,b). Injektive Einzelcodes können durch Nullsetzen alle verschwinden. | E09 · Fallidentitäten | Zwei gleich große disjunkte Erfolgsmengen. Bei null Erwerb ist die Retentionsquote undefiniert. |
| Consolidation · `weight_box`, `gap` | Konvexe Mischung bleibt im Einheitsintervall, der Abstand zum fixen schnellen Wert skaliert mit 1−r. | E09 · normierte Gewichte | r=2 kann überschießen. Ein bewegtes Ziel erlaubt erneute Abweichung. Keine Langzeitgarantie. |
| Growth · `hysteresis` | Positive Haltefrist und getrennte Schwellen schließen für dasselbe Fenster beide Entscheidungen aus. | E11 · lokale Belastung je Lernfenster | Bei Dauer null wären beide Allquantoren leer. Im Versuch gibt es nur Wachstum, keinen Abbau. |
| Growth · `fresh`, `reroute`, `prune` | Freie Identität und Platz erlauben genau einen Zuwachs. Einzeländerung lässt übrige Ziele unberührt. Löschen eines vorhandenen Elements verringert die Anzahl um eins. | E11 · Identitäten und Plätze | Wiederverwendung einer Identität fügt nichts hinzu. Kein Nachweis atomarer Rust-Transaktionen. |
| Growth · `budget`, `refund_cycle` | Positive vollständig bezahlte Mindestkosten begrenzen die Ereignisse. Alternierende Zustände 0 und 1 bleiben beschränkt und erlauben unbegrenzt viele Zuwächse mit Rückgabe. | E11 · Ressourcen und Ereignisse | Bei Nullkosten ist die Division unzulässig. Das Experiment hat nur einen Zuteilungstermin. |
| Growth · `plateau` | Monotone beschränkte natürliche Masse wird schließlich konstant. | E11 · Zellen je Schritt | `refund_cycle` ohne Monotonie, reelle Folge 1−1/(t+1) ohne Diskretheit. Keine Aussage über die Gewichte. |
| ScalingLaws · `ratio`, `increasing`, `factors` | Positive normierte Potenzmodelle erfüllen die Faktoridentität, bei positivem Exponenten strikte Monotonie. Im Produkt multiplizieren sich die Faktoren. | E06, E12 · dimensionslose Verhältnisse | Nullwerte, Interaktionen und wechselnde Exponenten verletzen die Voraussetzungen. Kein empirischer Exponent bewiesen. |
| ScalingLaws · `rounded`, `unfixed_tail` | Aufrunden nichtnegativer Modellwerte fügt weniger als eins hinzu. Endliche Tabellen erlauben konstante und linear wachsende Fortsetzungen jenseits der Daten. | E12 · Zellzahlen | Negative Werte bei natürlicher Rundung oder vorgegebene Funktionsklassen ändern die Aussagen. Keine Extrapolationsgarantie. |

## Prüfung

`bash check.sh` übersetzt den vollständigen Bibliotheks- und Forschungsstand,
prüft [CheckScaling](CheckScaling.lean), die Namen und die Wissenskarte.
Zusätzlich wurden die Axiomabhängigkeiten aller 81 neuen Sätze einzeln
mit `#print axioms` kontrolliert. Verwendet wurden höchstens `propext`,
`Classical.choice` und `Quot.sound`. Die neuen 19 Module ergänzen die vier
bestehenden Skalierungsmodule. 43 Hauptaussagen sind KM-1169 bis KM-1211,
38 weitere Sätze dienen als Beweisgrundlage. Entropie, Fano-Grenze,
physikalische Kanalraten und der statistische Schätzfehler sind offen.
