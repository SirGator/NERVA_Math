# Selektivität im Verlauf · Modellgrenzen und Messbezug zu LR-0078

Der [Sammelimport](../lean/Research/Selectivity.lean) umfasst sechs Module
mit 50 geprüften Sätzen. 43 davon stehen in der [Wissenskarte](../KNOWLEDGE_MAP.md)
unter KM-1317 bis KM-1359. Für die Prüfwerte siehe
[Randfälle](CheckSelectivity.lean), [Trajektorien](ReplaySelectivity.lean) und
[Tabellenabgleich](check_selectivity.py). [LR-0078](../investigations/LR-0078.md)
berichtet die Messungen und die Herkunft der Tabellen. Alle Funktionen auf Zellmengen
dienen der externen Auswertung. Der Organismus erhält daraus keine Anweisungen.

Zu jeder Zeile gehört das jeweils angegebene Modul unter `Research.Selectivity`.
In den ersten beiden Modulen bezeichnet θ die inklusive Feuerschwelle.
Ein statischer Potentialvergleich modelliert weder die vollständige Dynamik noch
deren numerische Ausführung mit Gleitkommazahlen.

## [LocalCompetition](../lean/Research/Selectivity/LocalCompetition.lean) · Schwellenvergleich

a und c sind gewünschte, b und d konkurrierende Potentiale in Einheiten
der Feuerschwelle. Die Zuordnung zu den Aufgaben erfolgt nur in der Analyse.

| Sätze | Bedingung und Schluss | Messbezug und Grenze |
|---|---|---|
| `margins` | Nach Abzügen u und v bleibt genau dann Selektivität, wenn u ≤ a−θ und v > b−θ. | Die strikte Grenze betrifft die Gegenantwort. Eine Gleichheit löst aus. |
| `shared_inhibition` | Ein gemeinsamer Abzug h ≥ 0 existiert genau für θ ≤ a und b < a. | Bei gleicher Stärke lässt sich die Rangfolge so nicht trennen. |
| `retention_and_acquisition`, `separate_only` | Zwei Antwortpaare erlauben den gemeinsamen Abzug genau für θ ≤ min(a,c) und max(b,d) < min(a,c). Bei θ=1 passen (2 und 1,5) und (1,2 und 1,1) einzeln, gemeinsam fehlt ein solcher Wert. | Geprüft wird die Existenz. Eine lokal auffindbare Hemmung ist offen. |
| `suppression_only`, `uniform_ceiling` | Reine Hemmung rekrutiert keine unterschwellige Zielantwort. Ein gemeinsames Maximum für beide Potentiale trennt keine bereits aktive Gegenantwort ab. | Eine solche Deckelung wirkt auf das ganze Potential. Der Tauschversuch begrenzt nur einen Beitrag. |

## [ContactExchange](../lean/Research/Selectivity/ContactExchange.lean) · Kontakttausch

Beim isolierten Tausch bleibt das übrige Gewebe fest. Mit w als vorheriger
effektiver Impulsstärke und d als neuer Distanz ergibt sich
min(0,4 und w) · exp(−d/5) für den Ersatzimpuls. In der Zusatzserie gilt
ein weiterer Divisor 1+k für k verschiedene aktive positive Eingänge.

| Sätze | Bedingung und Schluss | Messbezug und Grenze |
|---|---|---|
| `bounded_decay`, `contact_cap` | Für d,w ≥ 0 ist die Dämpfung in (0,1] und der Ersatzimpuls zwischen null und beiden Obergrenzen. | Gilt unmittelbar beim Anlegen, vor jeder Gewichtsanpassung. |
| `incident_bound` | Beide Austauschkennungen sind außerhalb der festen Restmenge. Grad bleibt gleich, Summe und Maximum der nominalen Impulsstärken wachsen nicht. | Eine mögliche Zustellung je Kontakt. Tatsächliche Anzahl und Koinzidenz bleiben offen. |
| `idle_safety`, `stale_counterexample` | Bei unveränderter Zielantwort und bisher fehlendem Altimpuls genügt eine Restreserve oberhalb der maximalen Ersatzstärke. Bei 0,75 Gegenpotential und θ=1 reichen bereits 0,4 zum Verlust. | Zwölf historische Leerlauffenster garantieren keinen Leerlauf bei der nächsten Probe. |
| `recruitment_window` | Für α,β > 0 und c < θ existiert eine Dosis x zwischen 0 und dem Deckel mit b+αx < θ ≤ c+βx genau für (θ−c)/β ≤ Deckel und (θ−c)/β < (θ−b)/α. | Zwei betroffene Zellen mit sonst festen Antworten. Gleichheit der Reserven bei gleicher Wirkung verhindert die Trennung. |
| `timing_margin`, `ranking_reversal` | Reihung bleibt bei je höchstens r µs Änderung und Abstand > 2r bestehen. Bei Quellzeiten 1000 und 1200 µs, Laufzeit 1500 µs, wechselt die bessere Quelle bei Zielzeit 2500 gegenüber 2700 µs. | Die Stabilität der ganzen Kandidatenmenge ist nicht vorausgesetzt oder bewiesen. |
| `load_antitone`, `fixed_four` | Der Quotient w/(1+k) fällt schwach mit k für w ≥ 0. Für w > 0 ist er genau ab k=3 höchstens w/4. | Verschiedene Kontaktzahlen bei verschiedenen Ausgangsstärken erlauben diesen Vergleich nicht. |
| `protected_margin`, `finite_load_counterexample` | Nach einem Impuls bleibt die Gegenantwort genau für w < (θ−b)(1+k) unter der Schwelle. Für jedes endliche k kann b = 1−0,4/(1+k) genau die Schwelle erreichen. | Keine positive Dosis sichert ohne Mindestreserve alle Fälle. Die Regel verarbeitet k lokal, ohne b für einen extern bezeichneten Gegenreiz zu kennen. |

## [ResponseHistory](../lean/Research/Selectivity/ResponseHistory.lean) · Zeitverlauf

Die Grundmenge besteht aus neuen A-Kennungen. Jede Messung enthält die
binären Antworten auf A und B an derselben Zelle in getrennten Kopien. Die
Identitäten stammen aus [GrowthEfficiency](../lean/Research/AESM/GrowthEfficiency.lean).
Erholung bedeutet hier wiederhergestellte Selektivität am Ende des B-Blocks.

| Sätze | Bedingung und Schluss | Messbezug und Grenze |
|---|---|---|
| `partition`, `failure_types` | Jede Kennung ist A-selektiv, mitaktiv, still oder B-selektiv. Die drei Verlustarten schließen Erhalt aus. | Vollständige binäre Paare nötig. Fehlende Messungen dürfen nicht als Stille eingehen. |
| `survivor_iff`, `concatenate` | Überleben erfordert Anfangszugehörigkeit und Selektivität in allen Proben. Teilfolgen lassen sich nacheinander auswerten. | Die leere Folge lässt die Ausgangsmenge unverändert. |
| `first_loss_balance` | Überlebende und die drei Erstverlustzähler ergeben die Ausgangszahl. | Bereits ausgeschiedene Kennungen werden beim nächsten Ausfall übergangen. |
| `first_subset`, `no_double_count` | Wenn jeder Fehler nur eine aus der laufenden Menge ausgeschiedene Kennung trifft, ist die Vereinigung der Erstfehler eine Teilmenge des Starts mit exakt der gezählten Größe. | Für beliebige Fehlerarten mit Wiederholungen würde die Summenregel versagen. |
| `recovery_iff`, `endpoint_balance`, `missed_interruption` | Enderfolg zerfällt in durchgehend selektive und mindestens einmal ausgefallene, nun wieder selektive Kennungen. Eine Zwischenprobe kann eine versteckte Mitaktivierung offenlegen. | Nur die 16 geprüften B-Zustände werden erfasst. |
| `robust_split` | Auch die nach Ruhe, Störung und Eingangsauslassung robusten A-Kennungen haben diese beiden disjunkten Verläufe. | Die Robustheitsdefinition verlangt den B-Endpunkt. Ein bloßer späterer Erfolg genügt nicht. |

## [Interventions](../lean/Research/Selectivity/Interventions.lean) · Eingriff und Kontrolle

| Sätze | Bedingung und Schluss | Messbezug und Grenze |
|---|---|---|
| `order_irrelevant`, `no_free_slot` | Disjunkte feste Listen für Zugänge und Abgänge ergeben dieselbe Endmenge in beiden Reihenfolgen. Ein Platz für einen bereits belegten Kontakt kann jedoch vor Abbau keinen Zugang aufnehmen. | Ressourcengesteuerte Neuwahl kann die Listen verändern. |
| `decomposition`, `no_interaction`, `same_endpoints` | Auf derselben Skala ist der Gesamteffekt Summe der beiden Einzelkontraste und der Wechselwirkung. Diese verschwindet genau bei gleichem Abbaukontrast mit und ohne Bildung. Zwei Endpunkte erlauben beide Vorzeichen. | Erfordert die vier Arme fixed, add, prune und both. Keine Aussage über die Unsicherheit. |
| `recovery_contrast`, `same_size_replacement` | Bei gemeinsamer Ausgangsmenge zerfällt die Differenz der Endzählungen in Erhalt und Erholung. Gleich große Mengen können komplett verschieden sein. | A-Vorlauf einschließlich Identitäten kontrollieren. |
| `cut_witness` | Wenn ausschließlich neu gesendete Nachrichten einer Leitung fehlen und sich die Ausgabe ändert, war die Nachrichtenliste nicht leer. | Die deterministische Restabbildung samt bereits laufenden Impulsen muss identisch sein. Nullwirkung schließt Redundanz nicht aus. |
| `difference_without_selection`, `cut_ambiguity` | Aktivität kann in beiden Richtungen wechseln, während Selektivität gleich bleibt. Die Zahl selektiver Zellen kann trotz disjunkter Kennungen konstant bleiben. | Bei Eingriffen zusätzlich Kennungen und Richtungen verfolgen. |

## [WeakInputs](../lean/Research/Selectivity/WeakInputs.lean) · Erste Entladung

Beiträge a,b,c treffen g,h,0 µs vor dem letzten Impuls ein.
Die reduzierte Summe lautet a·exp(−g/4000) + b·exp(−h/4000) + c.
Für die physikalische Lesart sind Abstände und Zeiten nichtnegativ.
Es gilt Ruhe zu Beginn, reine exponentielle Leckage, Schwelle eins,
kein Reset und kein hemmender Zwischenimpuls. Die hinreichenden
Schranken bleiben mit zusätzlichen nichtnegativen Beiträgen konservativ.

| Sätze | Bedingung und Schluss | Messbezug und Grenze |
|---|---|---|
| `three_required` | Bei höchstens 0,4 pro Beitrag erfordert die erste Entladung mindestens drei Summanden. | Mehrere Summanden derselben Quelle bleiben möglich. |
| `sufficient`, `short_starter`, `spatial_triplet` | Dreimal mindestens 0,36 mit höchstens 400 µs Spreizung genügt. Bei Gewicht 0,4 und Dämpfungslänge 5 reichen Distanzen bis 0,5. | Tatsächliche Amplituden bei Zustellung verwenden. Bewegungen und vorherige Änderung der Gewichte können die Werte verschieben. |
| `synchronous_only`, `no_individual_necessity` | Gleiche Impulse zu 0,4 erreichen gemeinsam die Schwelle und verfehlen sie bei 4000 µs Vorlauf der ersten beiden. Bei vier gleichzeitigen solchen Beiträgen darf jeder einzelne entfallen. | Kontaktzahl allein erklärt weder Wirkung noch Ausfall nach Einzelunterbrechung. |

## [Transfer](../lean/Research/Selectivity/Transfer.lean) · Bildvarianten

| Sätze | Bedingung und Schluss | Messbezug und Grenze |
|---|---|---|
| `both_variants`, `transfer_bounds`, `separate_success` | Auf identischen n Ausgangskennungen ist gemeinsamer Erhalt der Schnitt beider Erfolge. Bei u und v Einzelerfolgen liegt er zwischen max(0,u+v−n) und min(u,v). Zwei getrennte Erfolge können disjunkt sein. | Pro Richtung dieselben gehaltenen Kennungen in Zoom und Verschiebung prüfen. |
| `repeated_input`, `stable_contrast` | Identischer vollständiger Zustand mit identischen Reizen ergibt bei deterministischer Abbildung dieselbe Ausgabe. Umgekehrt können verschiedene Aktivitätsmengen dieselben selektiven Kennungen besitzen. | Eingabehash und Zustandskopie prüfen. Neue Aufnahmezeit allein zeigt keine Generalisierung. |
