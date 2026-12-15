# Grad, Überlappung und Zeitfenster · LR-0081 bis LR-0083

[Gemeinsamer Import](../lean/Research/LinkStudy.lean) · [Kleinsttests](CheckLinkStudy.lean) · [Parameterrechnung](LinkParameters.lean) · [Wissenskarte](../KNOWLEDGE_MAP.md) KM-1466 bis KM-1530

Die elf Module enthalten 84 Sätze. Die Tabellen nennen die Voraussetzungen und die konkrete Reichweite der Modellresultate. Sie verwenden ausschließlich endliche Mengen, deterministische Funktionen und explizite Summationsmodelle. Messungen und statistische Unsicherheit stehen jeweils im Versuchsbericht. Die Parameterrechnung hat keinen Rückkanal in die Simulation.

## [LR-0081](../investigations/LR-0081.md) · Grad und aktive Masse

### [Degree](../lean/Research/LinkStudy/Degree.lean) und [Waves](../lean/Research/LinkStudy/Waves.lean)

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| incidence, local_cap, global_cap, regular_count | Doppelte Zählung über Quellen und Ziele ergibt dieselbe Kantensumme. Ohne Zielschleifen hat ein Ziel höchstens N−1 verschiedene Eingänge. Bei einheitlichem Grad k gilt E=Nk. | Ein Kontakt pro Richtung und Paar. Mehrfachsynapsen fallen außerhalb des Zählmodells. |
| realize, balanced_iff, upper_count | Ist die Partnerwahl frei, lassen sich alle lokal zulässigen Zielgrade gleichzeitig realisieren. Für N>0 ist E≤N(N−1) notwendig und hinreichend für die Verteilung mit Graden ⌊E/N⌋ und ⌊E/N⌋+1. Genau E mod N Ziele liegen oberhalb des abgerundeten Mittels. | Keine Ausgangsobergrenze, keine räumlichen oder Zelltypvorgaben. |
| budget_dilution, regular_density | Für N>1 sinkt die Belegung E/(N(N−1)) bei festem E>0 streng. Im regulären Fall ist sie k/(N−1). | Belegung gerichteter Paare, unabhängig vom Volumen oder der Aktivität. |
| degree_not_outdegree, routing | Ein Eingang je Ziel erlaubt null bis drei Ausgänge in vier Zellen. Sogar mit je einem Ein- und Ausgang ermöglichen zwei Graphen unterschiedliche Zweischrittwege. | Gradfolgen bestimmen weder die Wirkung jeder Quelle noch einen bestimmten Pfad. |
| between, one_wave, chain, extinction | Die Kontaktzahl von einer Welle zur nächsten wird von beiden Seiten gezählt. Mindestens q Beiträge pro Empfänger und höchstens b pro Quelle ergeben nach h Schritten Mₕ qʰ ≤ M₀ bʰ. Für M₀ bʰ < qʰ bleibt die letzte Welle leer. | Einmalige aktive Vorgänger der unmittelbaren Vorwelle. Keine externen oder früheren Beiträge. Die Grenze ist keine Prognose der Rekrutierung. |

### [Sampling](../lean/Research/LinkStudy/Sampling.lean), [Counts](../lean/Research/LinkStudy/Counts.lean) und [Density](../lean/Research/LinkStudy/Density.lean)

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| exact_count, none_selected, threshold_count | Die Zerlegung jeder k-Auswahl in j markierte und k−j übrige Partner ist bijektiv für j≤k. Die Summe ab einer Mindestzahl zählt alle zulässigen Auswahlen. | Erst bei gleicher Wahrscheinlichkeit aller k-Teilmengen ist der Anteil eine Trefferwahrscheinlichkeit. |
| one_position, first_moment, direct_mean | Ein bestimmter Vorgänger ist in genau C(L−1,k−1) der k-Auswahlen aus L möglichen enthalten, für 1≤k≤L. Bei m vorab markierten Vorgängern und L>0 beträgt der Mittelwert mk/L. | L=N−1. Bei aktiver Zielzelle ist die Zielzelle selbst von den m Quellen abzuziehen. Die bedingte Verteilung nach einer Aktivitätsauswahl ist offen. |
| binom_eq, tail_eq, ratio_meaning, valid_denominator | Die ausführbare Rechnung über fallende Fakultäten stimmt mit den Binomialzahlen und der Mengenzählung überein. Jede ausgegebene Verhältniszahl hat positiven Nenner. | Unzulässige Stichprobengrößen liefern keine Verhältniszahl. |
| fixed_degree, larger_pool, fixed_share, fixed_budget | Für m=N/16 liefert konstantes k den Ausdruck k/16+k/(16(N−1)), streng fallend bei k>0. Anteil p liefert Np/16, Budget E liefert E/(16(N−1)). | Rationales Vergleichsmodell mit N>1, für einzelne Ziele mit realisiertem k oder passende Gruppenmittel. |
| subset_mean, target_bias, mean_not_threshold | Ein passender Teilgruppenmittelwert genügt für den linearen Erwartungswert. Eine Zielteilmenge kann aber stärker oder schwächer verdrahtet sein. Die Vektoren (0,2) und (1,1) haben gleiches Mittel und unterschiedliche Zahlen an Treffern bei Schwelle zwei. | Für gemischte Grade sind Schwellenanteile für jeden Grad getrennt zu bestimmen und passend zu gewichten. |

Bei k=64 und m=N/16 ergeben die exakten Zählungen für mindestens zwei markierte Vorgänger folgende Anteile, auf sechs Stellen gerundet. Das Ziel ist außerhalb der Eingangsgruppe. Diese Anteile betreffen mögliche Kontaktmengen für eine Zielzelle. Sie zählen keine Spikes oder abgeschlossenen Ketten.

| N | 128 | 192 | 256 | 320 | 384 | 512 |
|---|---|---|---|---|---|---|
| Anteil | 0,970692 | 0,952622 | 0,943291 | 0,937667 | 0,933920 | 0,929243 |

### [Coincidence](../lean/Research/LinkStudy/Coincidence.lean)

Am festen Zeitpunkt sei die Spannung r + Σᵢ aᵢ exp(−tᵢ/τ). Die Impulsalter tᵢ und τ>0 haben dieselbe Einheit, etwa µs. r enthält den verbleibenden Hintergrund an diesem Zeitpunkt. Es gibt keinen Reset zwischen Summanden.

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| limited, initial_floor, learned_floor | Für tᵢ≥0 und aᵢ≤w mit w≥0 erfordert das Erreichen der Schwelle θ die Ungleichung θ≤r+mw. Bei r=0, θ=1 sind für w=0,065 mindestens 16 und für w=0,82 mindestens zwei Beiträge nötig. | Nur bei höchstens einem Impuls pro Kontakt sind daraus Kontaktgrenzen ableitbar. Der maximale Einzelbeitrag ist keine garantierte Stärke. |
| floor_sum, robust_iff | Für m Beiträge von jeweils mindestens w≥0 und Alter in [0,h] ist θ≤r+mw exp(−h/τ) notwendig und hinreichend für das Erreichen in jedem zulässigen Fall. | Alle ältesten und schwächsten Beiträge müssen gemeinsam möglich sein. Das Erreichen ist am festen Zeitpunkt definiert. |
| dispersed, residual_matters | 16 Beiträge zu je 0,065 reichen bei Alter null. Nach einer Zeitkonstante reichen sie am Prüfzeitpunkt nicht mehr. Ein Beitrag 0,82 und Rest 0,2 genügen dagegen schon für Schwelle eins. | Aus der Endspannung folgt kein Beleg über zwischenzeitliche Entladungen. |

## [LR-0082](../investigations/LR-0082.md) · Überlappende Reize

### [Overlap](../lean/Research/LinkStudy/Overlap.lean) und [Shared](../lean/Research/LinkStudy/Shared.lean)

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| swap_removals, lower, attained, guarantee_iff, sixteen | Rivalenstellen und Auslassungen können in beliebiger Reihenfolge entfernt werden. Bei höchstens d verlorenen Stellen bleiben schlimmstenfalls max(0,private−d) private Stellen. Der Test für 16 Plätze trennt die Grenzen 8, 11 und 12. | Über alle möglichen Auslassungen. Private Stellen beziehen sich auf die angegebene Rivalenmenge. |
| retained_count | Bei d≤Anzahl der Reizstellen entsprechen die Größen der Restmengen der Auswahl von n−d Stellen ohne Zurücklegen. Die privaten Stellen sind markiert. | Bei uniformer Auswahl sind alle Restmengen gleich wahrscheinlich. Bei d>n ergibt natürliche Subtraktion Größe null. |
| strict_iff, ideal_gate | Sind nur Zielstellen aktiv, entscheidet mindestens ein privater Treffer die strikte Dominanz gegenüber einem Rivalen. Die absolute Zielquote kommt als eigene Bedingung hinzu. | Das ideale Modell bildet weder zusätzliche Entladungen noch die Dynamik verborgener Merkmale ab. |
| no_common_private, same_pairwise | Bei identischen paarweisen Überschneidungen des Ziels mit drei Rivalen sind null oder zwei insgesamt private Stellen möglich. | Paarweise Überlappung ist von der Überlappung mit der Vereinigung zu unterscheiden. |
| split, invariant_rank, quota, one_private_suffices | Ein gemeinsamer Kern, disjunkt von den privaten Anteilen, addiert bei fester Antwort denselben Betrag zu allen Zählungen. Drei aktive Kernstellen plus eine private Stelle können bei Gesamtquote vier genügen. | Exklusivitätsquoten zählen nur private Träger. Die Invarianz gilt für die Rangfolge im selben Ereignissatz. |
| full_overlap | Gleich große, vollständig überlappende Reizmengen liefern bei identischem Start unter derselben deterministischen Funktion dieselbe Antwort. | Zusatzinformation wie andere Reizzeitpunkte oder unterschiedliche Vorgeschichte ist ausgeschlossen. |
| dose_removed, compensated_iff, amplified, no_compensation | Beim Weglassen von o gemeinsamen Stellen entfällt ow. Für 0<o<n und w>0 muss die Einzelstärke zum Ausgleich auf nw/(n−o) steigen. Bei o=n ist kein Ausgleich möglich. | Nur additive Dosis. Eine Obergrenze der Einzelstärke kann Vorgaben unzulässig machen. |
| equal_charge | Dosen (0,75 und 0,75) und (1 und 0,5) führen trotz gleicher Summe zu null oder einem Treffer bei Schwelle eins. | Zwei getrennte Summationsorte. |

Bei 16 Stellen, vier Auslassungen und Mindestquote vier privater Stellen hat die uniforme Rechnung den Nenner 1820. Für Kernumfang 0 bis 8 sind alle Restmengen ausreichend, für 9, 10, 11 und 12 genau 1785, 1605, 1155 und 495. Ab 13 genügt keine. Diese Aussage über Eingangsstellen ist unabhängig von der Lernregel.

## [LR-0083](../investigations/LR-0083.md) · Zeitfenster und Verkettung

### [Timing](../lean/Research/LinkStudy/Timing.lean) und [Readout](../lean/Research/LinkStudy/Readout.lean)

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| change_of_time, cumulative, worst, covers_iff, same_direction | Ganzzahlige Fehler entlang eines festen Weges addieren sich. Betrag höchstens Startgrenze plus Summe der Einzelgrenzen. Bei konstanter Grenze j ist b+hj der kleinste sicher deckende Radius, wenn alle positiven Extremwerte gemeinsam zulässig sind. | µs je tatsächlich durchlaufener Stufe. Streuung der Leitungszeiten allein beschränkt zusätzliche Wartezeit bis zur Schwellenauslösung nicht. |
| interval, separated_iff, adjacent | Geschlossene Fenster mit geordneten Zentren sind genau dann getrennt, wenn ihre Radiensumme kleiner als der Abstand ist. Sichere Radiensumme an h und h+1 ist 2b+(2h+1)j. | Eine gemeinsame Randzeit genügt zur Mehrdeutigkeit. Andere Randkonventionen gesondert auswerten. |
| cancellation | Eine verspätete erste Ankunft und ein gleich großer entgegengesetzter zweiter Fehler lassen die Endzeit unverändert. | Abweichungen sind vorzeichenbehaftet. Physische Gesamtlaufzeiten müssen positiv bleiben. |
| widening, no_double_event, event_vs_cell, nondecreasing_score | Größere Fenster um dasselbe Zentrum enthalten alle früheren Treffer. Getrennte Fenster erfassen kein Ereignis doppelt, können aber dieselbe Zelle erneut enthalten. | Ein Ereignis ist ein Zeit-Zell-Paar. Pro Fenster wird jede Zelle höchstens einmal gezählt. |
| additional, survival, lost_in_wide, regained_in_wide | Erreicht ein Ziel die Quote und führt es strikt, bleibt es vorn, wenn die zusätzlichen Rivalentreffer kleiner als Vorsprung plus zusätzliche Zieltreffer sind. Breitere Fenster erlauben beide Ergebnisrichtungen. | Dieselben Ereignisse werden neu gelesen. Bei mehreren Rivalen muss jeder Vergleich gelingen. |

### [Composition](../lean/Research/LinkStudy/Composition.lean)

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| three_links, wrong_endpoint | In einer dreistufigen Funktionsverkettung entsprechen drei korrekte Antworten den korrekten lokalen Zuordnungen entlang des Sollwegs. Ein Endfehler verlangt dort mindestens einen Teilfehler. | Der Rückschluss von richtigem Ende auf richtige Zwischenschritte scheitert bereits in [LR-0080](../investigations/LR-0080.md). |
| union_of_misses, accumulated, joint_floor | Bei denselben Startfällen ist die gemeinsame Fehlerzahl höchstens die Summe der Teilfehlerzahlen. Bei drei Erfolgszahlen a,b,c unter n Fällen gibt es mindestens a+b+c−2n gemeinsame Erfolge. | Keine Annahme statistischer Unabhängigkeit. Bei negativer Untergrenze bleibt die triviale Nullgrenze. |
| transport, bottleneck | Injektive Zuordnung vervielfacht die Zahl schlechter Zwischenwerte beim Rücktransport auf Starts nicht. Ein nichtinjektiver Engpass kann vier Fälle an demselben Zwischenfehler scheitern lassen. | Eine Permutation sichert Eindeutigkeit. Unterschiedliche Zustandshistorien können trotzdem andere Antworten erzeugen. |
| different_alignment | Drei Einzelraten von je 3/4 erlauben in vier Fällen einen oder drei gemeinsame Erfolge. | Die Rate aller Schritte lässt sich aus Einzelraten allein nicht bestimmen. |

## Reproduzieren

Aus NERVA_Math werden keine Messdateien benötigt. Der Parameterprüfer gibt CSV auf der Standardausgabe aus.

```sh
lake build Research.LinkStudy
lake env lean -DwarningAsError=true research/validation/CheckLinkStudy.lean
lake env lean -DwarningAsError=true --run research/validation/LinkParameters.lean density
lake env lean -DwarningAsError=true --run research/validation/LinkParameters.lean overlap
lake env lean -DwarningAsError=true --run research/validation/LinkParameters.lean jitter
bash check.sh
```

Der Gradmodus gibt 224 exakte Verhältnisse und eine unzulässige Konfiguration für N=128, k=128 aus. Getrennte Zeilen für zwei realisierte Grade nennen jeweils die Zahl der Ziele mit diesem Grad. Die aktiven Quellen umfassen N/16 oder nach Auslassung 3N/64 Stellen, die geforderten Kontaktzahlen sind zwei und 16. Der Überlappungsmodus prüft 34 Kombinationen und der Zeitmodus 24. Die Bezugswerte des Zeitmodus sind b=0 und Δ=1500 µs. Alle drei Ausgaben sind theoretische Vergleichsrechnungen.
