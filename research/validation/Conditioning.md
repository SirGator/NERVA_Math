# LR-0087 · Kontextlernen und stabile Entwicklung

[Bericht](../investigations/LR-0087.md) · [Lean-Import](../lean/Research/Conditioning.lean) · [46 Modellbeispiele](CheckConditioning.lean) · [24 Zählprüfungen](CheckContextData.lean) · [Wissenskarte](../KNOWLEDGE_MAP.md)

Die 15 Module unter `Research.Conditioning` enthalten 142 Sätze.
KM-1694 bis KM-1782 bündeln die Kernaussagen. Die folgenden Tabellen
ordnen auch die Hilfssätze ihren Voraussetzungen und Messgrößen zu.
Ein Schritt bezeichnet eine Aktualisierung im jeweiligen Teilmodell.
Die Zahlen beziehen sich auf exakte reelle oder ganzzahlige Rechnungen.
Die Übereinstimmung mit Gleitkommawerten, der Ereignisreihenfolge und
den tatsächlich aktiven Zweigen im Rust-Lauf bleibt empirisch zu prüfen.

## Aus vorherigen Wirkungen lernen

| Modul und Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| [Branch](../lean/Research/Conditioning/Branch.lean) · `residual_box`, `reversed`, `half_response`, `residual_gain`, `identical_sum` | Für lokale Eingangssumme s ≥ 0 sinkt h = 1/(1+4s) streng von 1 und erreicht bei s = 1/4 die Hälfte. Der Rückgang bei Zusatz z ist 4z/((1+4s)(1+4s+4z)). Gleiche Summen verdecken die Zusammensetzung. |
| `write_box`, `idle_box`, `read_box`, `local_step`, `equilibrium` | Schnelle und langsame Spur f, l sowie H = (f+l)/2 bleiben im Einheitsintervall. Bei wiederholter Kopie mit festem s ist f = l = h der einzige Schreibfixpunkt. |
| `read_delta`, `reduction_iff`, `from_zero`, `idle_drop`, `return_contrast` | Schreiben ändert H um (5h−4f−l)/16. Aus null steigt H auch bei starker Wirkung. Ohne Kopie fällt H um f/8. Die Kontrastordnung der nächsten Schreibwerte gilt für gleiche Ausgangsspuren. |
| [Timescales](../lean/Research/Conditioning/Timescales.lean) · `train_step`, `idle_step`, `decomposition`, `uniform_start`, `two_rates`, `carry_falls`, `held_reduces`, `asymptote` | Nach k identischen Schreibvorgängen gilt H−h = ((1/2)ᵏ(f₀−h)+(7/8)ᵏ(l₀−h))/2. Der Abstand konvergiert gegen null. Bei gleichem Startwert oberhalb h sinkt H streng. |
| `pause_formula`, `lasting`, `pause_limit`, `persistent_after_failure`, `return_after_pause`, `mixed_direction` | Nach k Pausen bleibt l₀/2+(3/4)ᵏf₀/2. Eine einmalige Kopie ohne Antwort aus null hinterlässt mindestens 1/16. Bei Start (1,1) und s = 1/2 senkt sofortige Rückkehr H, nach zehn Pausen hebt dieselbe Rückkehr H gegenüber dem Pausenende. |
| [Context](../lean/Research/Conditioning/Context.lean) · `target_read`, `other_key`, `inactive_retains`, `protected_interval` | Der Zweig des vorherigen Bilds wird bei Kopie geschrieben. Andere Schlüssel behalten l über unbeschriebene Intervalle. Voraussetzung sind stabile Schlüssel ohne Ersetzung. |
| `leak_step`, `leak_gap`, `leak_loses`, `leak_limit`, `fast_limit` | Anhaltende Hemmung übertrifft die Variante mit langsamem Zerfall um (1−(15/16)ᵏ)l₀/2. Der positive Abstand erfordert l₀ > 0 und k > 0. Die schnelle Variante und beide zerfallenden Spuren gehen in langen Pausen gegen null. |
| `shared_gap`, `merging`, `shared_conflict`, `lost_access` | Wiederholtes gleiches Schreiben unter einem gemeinsamen Schlüssel löscht die Differenz zweier Vorgeschichten im Grenzwert. Eine skalare Spur kann zwei Werte im Abstand > 2ε nicht zugleich bis ε treffen. Erhalt und Zugriff sind getrennt zu prüfen. |

## Sensorischer Kontext und Motorstrom

| Modul und Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| [Tonic](../lean/Research/Conditioning/Tonic.lean) · `dot_bounds`, `length_bounds`, `length_positive`, `same_lower`, `other_upper` | Im synthetischen Modell mit 64 gleich hellen Stellen, dunkler Gegenfläche und sieben begrenzten Markern ergibt sich Cosinus ≥ 64/71 innerhalb einer Klasse und ≤ 7/64 zwischen Klassen. |
| `fixed_threshold`, `stable_reuse`, `small_error` | Die Schwelle 0,85 trennt diese Geometrie auch bei absolutem Fehler ≤ 0,05. Eine passende 7:1-Mischung bleibt im Bereich. Die tatsächliche Fehlergrenze muss gesondert geprüft werden. |
| [Offset](../lean/Research/Conditioning/Offset.lean) · `contribution`, `blend`, `initial`, `positive_length`, `squared`, `cosine_lower` | Bei nichtleerer endlicher Darstellung mit Komponenten in [m,M], 0 < m ≤ M, folgt aus mM(x²+y²) ≤ (m²+M²)xy durch Summieren und die Normschranke Cosinus ≥ 2mM/(m²+M²). |
| `length_scaled`, `cosine_scaled`, `cone_bound`, `bright`, `intensity_cutoff`, `sharp` | Getrennte positive Skalierungen bewahren die Grenze. Vertauschte Zweiervektoren erreichen sie. Bei Pegeln H bis H+90 garantiert sie ab ganzzahligem H = 114 mindestens 0,85 und bei H = 165 mindestens 187/205. Ein schwächerer garantierter Wert lässt die Trennung offen. |
| [Mixture](../lean/Research/Conditioning/Mixture.lean) · `combination`, `nonzero`, `preserves`, `unit`, `repeated` | Für feste Referenz w und Einheitsvektoren mit Skalarprodukt ≥ τ ≥ 0 zu w erhält jede normierte, von null verschiedene Mischung mit nichtnegativen Gewichten die Schranke. Die Dreiecksungleichung reicht. Iteration setzt die Eigenschaft für alle zugemischten Bilder voraus. Messungen an Endbildern decken die Zwischenbilder nicht ab. |
| [Motor](../lean/Research/Conditioning/Motor.lean) · `drive_bounds`, `silent_novelty`, `opposite_sign` | Neuheit max(H−h,0) verschwindet bei s = 0. Bei f = 0, l = 1 und s = 1/2 ist sie 1/6, obwohl H um 1/24 steigt. |
| `envelope`, `guaranteed_negative`, `substituted_read`, `same_read_iff`, `masked_loss` | Für Hintergrund in [−0,4; 0,4], normierte Aktivität und Neuheit, Adaptation in [0; 4] und H in [0; 1] liegt der Strom in [−3,12; 0,65]. H > 0,325 genügt für negatives Vorzeichen. Wird nur H durch K ersetzt, ändert sich der Strom um 2(H−K). Die Motorantwort hängt zusätzlich von der Dynamik ab. |
| `boundary_contamination`, `no_source_test` | Ein Wechsel zwischen Kopie und Rückkehr oder eine fremde Änderung kann dieselbe Eingangssumme liefern. Aus dem lokalen Signal allein folgt keine eindeutige Verursachung. |

## Schleifen und Exploration

| Modul und Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| [Recurrence](../lean/Research/Conditioning/Recurrence.lean) · `same_future`, `loop_iff`, `finite_return`, `visible_repeat`, `visible_complete` | Eine deterministische autonome Dynamik auf N vollständigen Zuständen wiederholt innerhalb N+1 Beobachtungen einen Zustand. Eine Zustandsperiode erzwingt eine sichtbare Periode. Die Umkehrung benötigt etwa injektive Beobachtung. |
| `late_exit`, `hidden_rotation`, `rejoin`, `temporary_escape`, `repetition_cost` | Zähler können nach beliebig langer Wiederholung ausbrechen. Auch bei konstanter Ausgabe kann der Zustand wechseln. Nach Rückkehr zum selben Zustand und derselben Regel wiederholt sich die Zukunft. Mindestens δ Nettoverlust je Schritt begrenzt die Länge n durch nδ ≤ Anfangsreserve. |
| [Explore](../lean/Research/Conditioning/Explore.lean) · `seen_in_period`, `coverage_ceiling`, `alternating_trap`, `outcome_collapse` | Eine Periode p erreicht innerhalb der Schleife höchstens p Wahlmöglichkeiten. Alternieren kann eine dritte auslassen. Verschiedene Aktionen können dieselbe Wirkung haben. |
| `cumulative`, `blocks_cover`, `forgotten_after_coverage`, `marginal_trap` | Wenn jeder unvollständige Block der Länge k eine neue Wahl bringt, genügen k mal Anzahl der Möglichkeiten. Kumulative Abdeckung belegt keinen späteren Abruf. Gleiche Wahlhäufigkeiten pro Zeitpunkt erlauben unterschiedliche Abdeckung je Verlauf. |
| [Competition](../lean/Research/Conditioning/Competition.lean) · `repeated_lead`, `capture`, `eventual_release`, `release_iff`, `no_release_at_limit` | Für konstanten Rivalen und wiederholte Kopien aus null mit festem s wird der Vorsprung b−gH bei g ≥ 0 irgendwann negativ genau für b < gh. Bei Gleichheit und g > 0 bleibt der Vorsprung in jedem endlichen Schritt positiv. |
| `noise_margin`, `waiting_instead`, `incentive_cancels`, `coverage_margin` | Gemeinsame Hemmung lässt die Rangfolge unverändert. Absolute Schwellen können Warten erzwingen. Bei Störungen ≤ r und Auswahl des Maximums reicht ein Vorsprung unbesuchter Alternativen um mehr als 2r für vollständige Abdeckung. Dieser Vorsprung ist eine zu prüfende Voraussetzung. |
| [Evidence](../lean/Research/Conditioning/Evidence.lean) · `complementary`, `unchanged_histogram`, `phase_only`, `tick_gate` | Für zwei komplementäre Abschnitte mit je 120 Entscheidungen begrenzen gleiche Häufigkeiten pro Befehl den Erfolg auf 120/240. Auch eine reine Phasenuhr kann treffen. Fünf Prozentpunkte auf 240 Entscheidungen entsprechen zwölf Fällen. |
| `carried_or_relearned`, `single_outlier`, `many_small_wins` | Gleiche Früh- und Endergebnisse lassen zwischenzeitlichen Verlust zu. Eine zusätzliche Funktion im Mittel und Gewinn in drei Vierteln der Paare implizieren einander nicht. |

## Ressourcen und räumliche Verteilung

| Modul und Sätze | Bedingung, Folgerung und Grenze |
|---|---|
| [Allocation](../lean/Research/Conditioning/Allocation.lean) · `impossible`, `packed_limit`, `spill`, `forced_targets` | Bei Z Zielen mit je k Plätzen, H aktiven Zustellungen und Schwelle t > 0 erreichen höchstens min(Z,⌊H/t⌋) Ziele die Schwelle. Für k ≥ t sind es mindestens ⌈max(0,H−Z(t−1))/(k−t+1)⌉. Für k < t bleibt die Menge leer. |
| `same_dose`, `full_tile`, `partial_tile` | Acht Zustellungen auf vier Ziele können null oder zwei dreifach belegte Ziele liefern. Bei 16 bzw. 12 Quellen mit je 16 Kontakten sind höchstens 85 bzw. 64 Ziele dreifach belegt. Für eine notwendige Spikebedingung gelten zusätzlich die Amplituden-, Rest- und Schwellenannahmen aus [LR-0086](../investigations/LR-0086.md). |
| [Regions](../lean/Research/Conditioning/Regions.lean) · `cells_nonnegative`, `recruitment`, `rate_box`, `arrivals`, `incoming_total` | Normierte weiche Regionsgewichte liefern nichtnegative Masse und auf positiver Masse normierte Rekrutierung zwischen null und eins. Die Eingangsanteile summieren sich zur Kontaktzahl. |
| `density_growth`, `rescale`, `weighted_degree`, `regional_ceiling`, `indistinct` | Bei positivem Volumen entscheidet das Verhältnis Masse zu Volumen über die Dichte. Massenverrechnete Grade summieren sich zur Kontaktzahl E. Die regionale Gradgrenze d erzwingt E ≤ dN. Identische Regionsgewichte können verschiedene Zellidentitäten verdecken. |
| [Balance](../lean/Research/Conditioning/Balance.lean) · `recruitment_iff`, `common_drive`, `dilution`, `unbalanced_scaling` | Im Summenmodell zählt E−I ≥ θ. Gleiche additive Beiträge ändern die Differenz nicht. Bei E ≤ I hilft gemeinsame Vergrößerung aus Stille nicht. Bei E > I ist k ≥ θ/(E−I) erforderlich und hinreichend. |
| `phase_counterexample`, `activity_box`, `clamped_oscillator` | Zeitversatz kann bei gleicher Ladung einen anderen Ausgang erzeugen. Eine Schranke qB+u ≤ B bei q ≥ 0 erhält unter der angegebenen Rekursion die obere Grenze B. Beschränkte Aktivität kann oszillieren. |
| [Resources](../lean/Research/Conditioning/Resources.lean) · `total`, `maximum_activity`, `standing_cost`, `volume_budget` | Für Kosten mM+cC+aA pro Fenster in gemeinsamer Einheit zerlegen normierte Regionalanteile das Budget. Dichte ρ, Volumen V, Grad k und Aktivitätsrate r ergeben Kosten ρV(m+ck+ar). |
| `activity_horizon`, `sustainable`, `density_cost` | Bei a > 0 begrenzt Anfangsvorrat plus Zufluss abzüglich bezahlter Grundkosten die Summe der Aktivitäten. Für dauerhaft konstante Last genügen Zufluss und Speicherkapazität jeweils mindestens in Höhe der Kosten. Diese Bilanz setzt Bezahlung voraus und schätzt keine physische Leistungsaufnahme. |

## Prüfen

```bash
lake build Research.Conditioning
lake env lean -DwarningAsError=true research/validation/CheckConditioning.lean
lake env lean -DwarningAsError=true research/validation/CheckContextData.lean
LEAN_NUM_THREADS=3 bash check.sh
```

Die Zählprüfungen rechnen mit exportierten Zählern und Nennern. Die
Korrektheit der Aufzeichnung, die Unabhängigkeit der Versuchsstarts
und die Übertragbarkeit auf neue Umgebungen bleiben eigene Prüffragen.
