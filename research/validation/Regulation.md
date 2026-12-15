# Stationäre Entwicklung und Mustertrennung · Modellgrenzen für LR-0079

[Lean-Import](../lean/Research/Regulation.lean) · [Randfälle](CheckRegulation.lean) ·
[Tabellenprüfung](check_regulation.py) · [Ausführbare Auswertung](ReplayRegulation.lean) ·
[Versuchsbericht](../investigations/LR-0079.md)

Der Namensraum `Research.Regulation` enthält 78 geprüfte Sätze.
Die [Wissenskarte](../KNOWLEDGE_MAP.md) dokumentiert unter KM-1360
bis KM-1431 die Aussagen und Geltungsbereiche von 72 Sätzen.
Die sechs Hilfssätze unterstützen die endliche Mengenrechnung.
Diese Tabelle ordnet auch sie den Messungen zu. Die formalen Modelle
sind Vergleichsmodelle. Insbesondere dient jede Rechnung über A, B,
C und D ausschließlich der Auswertung.

## 1 · Stationäre Entwicklung

Grundlage sind die permanenten natürlichen Kennungen und euklidischen
3D-Punkte aus [DynamicGeometry](../lean/Research/AESM/DynamicGeometry.lean).
Die Gültigkeit des gerichteten Multigraphen fordert lebende Endpunkte
und positive Laufzeiten. Leitung und Gewicht dürfen sich ändern.

| Modul und Sätze | Voraussetzung und Ergebnis | Grenze und Messbezug |
|---|---|---|
| [Stationarity](../lean/Research/Regulation/Stationarity.lean) · KM-1360–1367 · `old_sites`, `fresh_site`, `valid_extension` | Beim Zuwachs haben bisherige Orte Vorrang. Nur neue Kennungen erhalten den vorgeschlagenen Ort. Alle zuvor gültigen Kontakte behalten beide gültigen Endpunkte. | Graphreferenzen sind logische Kennungen. Speicheradressen, Rust-Serialisierung und Warteschlangen werden separat getestet. |
| `fixed_length`, `permanent_site`, `recycled_identity` | Dieselbe lebende Zelle bleibt über eine Folge ortsfester Schritte am Anfangsort. Unveränderte Endpunkte erhalten die Distanz. Entfernen und Wiederverwendung einer Kennung widerlegen die Aussage ohne durchgehende Identität. | Aufeinanderfolgende Fenster statt nur Anfang und Ende prüfen. |
| `renewal_without_motion`, `delay_freedom` | Zulässige neue Kontakte und positive Laufzeiten benötigen keine Ortsänderung. | Ein räumlicher Kandidatenradius oder ein Ressourcenlimit kann die Wahl zusätzlich einschränken. |
| [LocalAccounts](../lean/Research/Regulation/LocalAccounts.lean) · KM-1368–1372 · `approved_iff`, `local_balance` | Zufuhr und Bestand werden lokal gekappt. Nach vorrangigem Grundbedarf muss eine optionale Zahlung vollständig gedeckt sein. Zusammen mit tatsächlichem Verbrauch und Überlauf bleibt die Bilanz exakt. | Einheiten sind dimensionslose Quanten je Fenster. Fehlbetrag ist keine Ausgabe. |
| `funded_birth`, `simultaneous_budget`, `stale_approval` | Bei vollständig finanzierter Geburt kürzt sich der interne Guthabenübertrag heraus. Neue gleich teure Kontakte brauchen gleichzeitig Platz und Deckung. Zweimaliges Prüfen desselben alten Bestands kann das Konto überziehen. | Startguthaben neuer Zellen ist im Versuch null. Variable Preise erfordern die Summe tatsächlicher Einzelkosten. |

## 2 · Mustertrennung und Identität

A, B bezeichnen hier Antwortmengen der beobachteten Zellen. U zählt
die Vereinigung, I den Schnitt, E die symmetrische Differenz, M die
Summe beider Einzelzählungen und n die Zahl beobachtbarer Zellen.
Bei U = 0 ist die Jaccard-Überlappung undefiniert. Für den wirksamen
Trennwert S zählt jede einseitig oder beidseitig leere Probe als null.

| Modul und Sätze | Voraussetzung und Ergebnis | Grenze und Messbezug |
|---|---|---|
| [PatternSeparation](../lean/Research/Regulation/PatternSeparation.lean) · KM-1373–1383 · `absent`, `active_union`, `union_split`, `ratio` | U = E + I und M = U + I. Bei zwei aktiven Antworten gilt U > 0 und S = 1−I/U = E/U. | PS-01 bis PS-06 beziehen sich auf dieselbe Kennungsmenge je Paar. |
| `unit_interval`, `perfect`, `one_sided`, `asymmetric_performance` | S liegt in [0,1] und ist genau bei disjunkten, nichtleeren Antworten eins. Ohne Aktivitätsbedingung kann schon eine stumme Seite eins ergeben. Selbst S = 0,9 lässt B ohne eigene exklusive Zelle zu. | Antworten einzeln ausweisen. Ein hoher Mittelwert allein sichert keine Selektivität in beiden Richtungen. |
| `threshold_test`, `gain_iff`, `fixed_mass` | Bei beidseitiger Aktivität erlauben Kreuzprodukte exakte Schwellen- und Gewinnprüfungen. Für festes M steigt S genau bei abnehmendem I. | Unterschiedliche Nenner verbieten einen Vergleich nur anhand der Schnittzahlen. |
| `density_ceiling` | Für U ≤ n und beide Seiten aktiv gilt S ≤ 2−M/n. | Die beobachtete Kapazität ist N minus alle ausgeschlossenen Anschlüsse. |
| [MaskReadout](../lean/Research/Regulation/MaskReadout.lean) · KM-1384–1386 · `bit_count`, `decoded_inter`, `decoded_union`, `decoded_counts`, `decoded_activity`, `decoded_score`, `excluded_ports` | Bis zur Kennungsgrenze stimmen bitweises Zählen, Schnitt, Vereinigung und rationale Trennung mit den Mengendefinitionen überein. Ausgeschlossene Anschlüsse begrenzen den Restpool. | Der Prüfer verwirft hohe Bits und Antworten an Eingängen. Druckrundung von S bis 10⁻¹², exakte Integerprüfung der Zählungen und Kennungen. |
| [Inhibition](../lean/Research/Regulation/Inhibition.lean) · KM-1387–1391 · `thinning_rule`, `exclusive_loss`, `shared_loss` | Bei reiner Verkleinerung beider Mengen und fortbestehender Aktivität wächst S genau für ΔI·U > I·ΔU. Beide Differenzen sind Verluste gegenüber dem Ausgang. Reiner Exklusivverlust genügt nie. Bei E > 0 genügt ΔI > 0 und ΔI ≥ ΔU. | PS-02 prüft zusätzlich die Teilmengenannahme. Rekurrente Wirkung kann neue Kennungen aktivieren. |
| `common_drive`, `intermediate_peak` | Bei festen Potentialen und positiven Hemmungsempfindlichkeiten α,β müssen die durch α,β dividierten Zielreserven einen gemeinsamen nichtnegativen Wert oberhalb beider Gegenreserven zulassen. Ein Drei-Zellen-Beispiel trennt bei mittlerer Hemmung am besten. | Externe Potentialanalyse in Einheiten der Schwelle, keine Instruktion für die Zellen. |
| [Identity](../lean/Research/Regulation/Identity.lean) · KM-1392–1397 · `stable_capacity`, `robust_activity`, `robust_floor` | Die Zahl r robuster Paare erfordert mindestens 2r exklusive Kennungen. Für r > 0 folgt S ≥ 2r/U in der Auslassungsprobe. | PS-04 und PS-05 verwenden dieselben Kennungen wie [GrowthEfficiency](../lean/Research/AESM/GrowthEfficiency.lean). |
| `no_acquisition`, `silent_baseline_not_enough`, `loss_budget` | Ein unveränderter perfekter Code und ein Wechsel der Antwortträger nach Erwerb können jeweils null robuste Paare ergeben. Mit Zwischenproben begrenzen Erstverluste die Differenz zum durchgehenden Erhalt. | In den Hauptreihen fehlen Zwischenproben innerhalb der 16 B-Fenster. |
| [Sequence](../lean/Research/Regulation/Sequence.lean) · KM-1398–1403 · `input_overlap`, `identical_drives`, `saturation_limit` | Zwei 32er-Pulse mit k gemeinsamen Stellen haben 64−2k exklusive Orte. Identische Eingaben unter identischen Bedingungen können keine Ordnung trennen. Bei zwei mindestens zu 90 % rekrutierten Antworten gilt S ≤ 0,2. | Eine einzelne gesättigte Richtung reicht für die Schranke nicht aus. |
| `triple_requires_joint`, `reused_third`, `distinct_third` | Der gemeinsame Nachweis nach C erfordert bereits robuste A- und B-Kennungen. C kann eine davon wiederverwenden. Bei zusätzlicher disjunkter C-Kennung sind drei Zellen nötig. | Die C-Neuheit gilt nur relativ zum Reizpaar C/D. |
| [Study](../lean/Research/Regulation/Study.lean) · KM-1404–1407 · `total_valid`, `valid_fraction`, `activity_ceiling`, `conditional_reversal`, `gain_beyond_baseline` | Bei mindestens einem gültigen Paar ist das Mittel über alle Fälle gleich Aktivitätsquote mal bedingtem Mittel. Bei Ausschluss der Stille kann sich die Rangfolge umkehren. Ein größerer Zugewinn verlangt ein Anwachsen der Differenz zur Kontrolle seit der Vorprobe. | Gleiche Gewichte pro Sitzung. Intervalle und statistische Unabhängigkeit sind empirische Fragen. |

## 3 bis 8 · Bedingte Modelle für weitere Versuchsreihen

| Modul und Sätze | Voraussetzung und Ergebnis | Grenze und Messbezug |
|---|---|---|
| [TemporalStability](../lean/Research/Regulation/TemporalStability.lean) · KM-1408–1413 · `common_clock`, `discriminative_band`, `accumulated_leak` | Eine gemeinsame positive Skalierung von Zeitabstand und Leckzeit ändert das Zweiimpulspotential nicht. Die Integrationsgrenze muss zur Trennung im halboffenen Abstandsintervall liegen. Reine Leckage multipliziert den Startwert mit exp(−Σ Δt/τ). | Zeit und Zeitkonstante in derselben Einheit. Zwischenströme und Reset verändern die Rechnung. |
| `feedback_decay`, `input_tube`, `small_voltage_large_spike` | Bei einheitlicher Kontraktion q < 1 fällt die nichtnegative Differenz ab. Bei additiver Störung bis δ bleibt die Schranke δ/(1−q) invariant. Beliebig nahe Potentiale können dennoch auf verschiedenen Seiten der Schwelle liegen. | Eine solche Vergleichsschranke für die Rust-Dynamik wurde nicht nachgewiesen. |
| [RelayFiltering](../lean/Research/Regulation/RelayFiltering.lean) · KM-1414–1418 · `relabeling`, `merged_sources`, `order_loss` | Injektive Umnummerierung erhält S. Zusammenlegung kann perfekte Trennung vernichten. Eine bloße Vereinigungsmenge trägt keine Reihenfolge. | Räumliche Rasterreduktion kann andere Informationen erhalten. |
| `feedback_collision`, `context_confound` | Gleiche projizierte Folgen aus gleichem vollständigem Startzustand bleiben auch mit Rückkopplung gleich. Verschiedene Startzustände allein können maximale Trennung vortäuschen. | Visueller Versuch mit festen bevorzugten Wegen. Keine Aussage über eine biologische Thalamusfunktion. |
| [Maturation](../lean/Research/Regulation/Maturation.lean) · KM-1419–1423 · `cumulative`, `mature_iff`, `no_regression`, `same_age_different_stage`, `protection_window` | Nichtnegative lokale Bestätigungen ergeben ohne Vergessen den gekappten Summenstand. Gleiches Alter lässt verschiedene Stadien zu. Bei einer Sperrdauer in Höhe des Zählers sichert die Schwelle die Mindestfrist. | Dieses Vergleichsmodell unterscheidet sich vom festen externen Schwellenzeitplan und einer erneuerbaren Sperre fester Dauer. |
| [PathEconomy](../lean/Research/Regulation/PathEconomy.lean) · KM-1424–1431 · `serial`, `totals`, `path_limit`, `longer_but_cheaper`, `failed_trials_cost` | Für Kosten m+a·f+b·ℓ je Kante und positive ganzzahlige Laufzeiten summieren sich Kosten und Laufzeiten serieller Pfade einschließlich Wiederholungen. Ein direkter Weg kann billiger und langsamer sein. Kosten pro Erfolg müssen Fehlschläge einbeziehen und bleiben bei null Erfolgen undefiniert. | Koeffizienten müssen auf dieselbe Einheit und denselben Horizont normieren. Gemessene Kontenpreise verwenden eigene diskrete Regeln. |
| `scale_ratio`, `fits_budget`, `single_point` | Für c·N^α mit c,N > 0 wirkt ein Faktor k > 0 als k^α. Ein Mindestbudget nach Aufrundung lässt sich exakt prüfen. Verschiedene Exponenten können denselben Referenzpunkt treffen. | Die Größenformel ist eine optionale Referenz. Die Stichprobe identifiziert weder Exponenten noch biologische Proportionen. |
