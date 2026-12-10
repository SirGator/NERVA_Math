# Beweiskatalog

Dieser Ordner ist das **Register** der formalen Beweise: Welcher Satz steht
wo, welche Annahmen trägt er, und welche Untersuchung hat ihn erzeugt?

Die Quelle der Wahrheit sind die Lean-Module; dieses Verzeichnis verweist auf
sie und ordnet sie ein.

## Beweisregister und Wissenskarte — zwei verschiedene Register

Dieses Verzeichnis ist ein **Beweisregister**: Es zählt, welcher Satz wo steht.
Die [`../KNOWLEDGE_MAP.md`](../KNOWLEDGE_MAP.md) ist ein **Erkenntnisregister**:
Es zählt, welche Aussage *über neuronale Systeme* aus den Beweisen folgt.

Die beiden Zahlen dürfen nicht verwechselt werden:

```text
 183  Sätze in diesem Register (Forschungsbereich)
      ├──  51  zitiert in der Wissenskarte
      └── 132  Hilfssätze (LEM), die eine Aussage tragen
 104  katalogisierte Aussagen   →  11 Erkenntnisse (F-1 … F-11), 9 Mechanismen (M-1 … M-9)
```

Für **eine** wissenschaftliche Erkenntnis können Dutzende Hilfssätze nötig sein.
Deshalb ist die Zahl der Sätze kein Maßstab für den Erkenntnisgewinn, und
deshalb führt die Wissenskarte die Hilfssätze nicht einzeln auf: sie zählt sie
je Modul.

Die Zuordnung in beide Richtungen ist maschinell geprüft
(`validation/check_catalog.py`): jeder zitierte Lean-Name der Karte ist in Lean
auflösbar, und die Satzzahlen je Modul werden aus den Lean-Quellen
nachgerechnet.

| Fragen | Antwort |
|---|---|
| Welcher Satz steht wo? | dieses Verzeichnis |
| Welche Aussage trägt er? | [`../KNOWLEDGE_MAP.md`](../KNOWLEDGE_MAP.md) |
| Ist er bewiesen? | `../STATUS.md` |
| Wohin führt er? | die Abhängigkeitsketten in der Karte, §6 |

## Modulübersicht

| Modul | Zeilen | Inhalt | Untersuchung |
|---|---|---|---|
| `Research.Framework` | Rahmen, `run`, `System.Reachable`, `System.LocalRule` | `LR-0001` |
| `Research.Goals` | G0–G7, Meilenstein-Prädikate | `LR-0002` |
| `Research.Dependencies` | Abhängigkeiten zwischen den Zielen | `LR-0006` |
| `Research.Necessary` | notwendige Bedingungen, Unmöglichkeitsaussagen | `LR-0004` |
| `Research.Counterexamples` | formale Gegenbeispiele | `LR-0003` |
| `Research.Model.TwoAssociation` | Zwei-Assoziations-Modell, erster Meilenstein | `LR-0005` |
| `Research.Model.SoftLanding` | Übertragung auf die weiche Landung | `LR-0008` |
| `Research.NERVALink` | Anknüpfung an die Bibliotheksverifikation | `LR-0009` |
| `Research.Model.Sequential` | vollständiger sequenzieller A/B-Nachweis | `LR-0010` |
| `Research.Model.Horizon` | Erhaltungshorizont, zwangsläufiges Vergessen | `LR-0011` |
| `Research.Model.Coupling` | Kanalkopplung über den postsynaptischen Antrieb | `LR-0012` |
| `Research.Model.PoolProjection` | Gesättigte Budgetprojektion eines Synapsenpools | `LR-0015` |
| `Research.Model.Combined` | Teilinvarianten und Interferenz im gemeinsamen Zeitstapel | `LR-0015` |
| `Research.Model.RecruitedNetwork` | Rekrutierung mit lokaler Koinzidenz und Hemmung im 4×8×4-Netz | `LR-0016` |
| `Research.Model.RecruitedEvaluation` | Nativer Teilreizabruf, Vorhersagepartition und Erhalt | `LR-0017`, `LR-0018` |
| `Research.Model.RecruitedProtection` | Nativer Erhalt unter beliebigen Folgereizen bei lokalem Abgleich | `LR-0018` |
| `Research.Model.RecruitedTiming` | Zustandsäquivalenz bei Zeitversatz und Erhalt unter beobachteten Folgefenstern | `LR-0020` |
| `Research.Model.RecruitedRegulation` | Verlustbudget, positiver Rest und Abruf unter reellen lokalen Gewichtsänderungen | `LR-0021` |
| `Research.Model.RecruitedDevelopment` | Sichtbarkeit, Pruning-Gegenbeispiel, Gradgrenze und Zeitgrenze für Nutzenevidenz | `LR-0022` |
| `Research.Model.RecruitedScaling` | Endliche Ausgangskapazität und berechenbare Kreuzungszeit der Nutzenspur | `LR-0023` |
| `Research.Model.RecruitedInterleaving` | Gruppenformation unter Gradgrenze, Reservierungen und Probezeit über den Wiederbesuchsabstand | `LR-0024` |
| `Research.Model.RecruitedDevelopmentClock` | Zeitverschiebung, Altersgrenze und geschlossener Fensterrand bei Spike-gesteuerter Formation | `LR-0025` |
| `Research.Model.RecruitedAfferentBudget` | Notwendige Afferenzen für die Ablehnung von vier überlappenden Nachbarn ohne Unterstützung des Pools | `LR-0026` |
| `Research.Model.RecruitedPriority` | Auswahl nach Evidenzzahl und früherer Stütze. Mehrdeutigkeit identischer Teilreize. | `LR-0027` |
| `Research.Model.RecruitedDevelopmentBatch` | Periodische Fristen, inklusive Fälligkeit und Laufhorizonte des nativen Strukturcontrollers | `LR-0029` |
| `Research.Model.RecruitedConsolidation` | Zeitlich getrennte Bestätigung, Anschluss am Zeitanker und passiver Erhalt bei langsamerer Nutzenspur | `LR-0030` |
| `Research.Model.RecruitedLateLearning` | Selektivität über getrennte Lernphasen und Ausgangskapazität ohne Wiederverwendung früherer Zuordnungen | `LR-0031` |
| `Research.Model.RecruitedForecast` | Leitungslatenz, Vorlauf und lokales Paarfenster bei nativer Vorhersage | `LR-0032` |
| `Research.Model.RecruitedForecastAdaptation` | Strikte lokale Bestätigung und geometrische Schranke bei wiederholter Depression | `LR-0033` |
| `Research.Model.RecruitedGeneralization` | Native Hamming-Marge, Abdeckung im Pool und konstruktiver G6-Teilreizzeuge | `LR-0034` |
| `Research.Model.RecruitedRecombination` | Disjunkte Abdeckung, Einzelsieger-Schranke, überlappendes Gegenbeispiel und konstruktiver G7-Zeuge | `LR-0035` |
| `Research.Model.RecruitedContextPrediction` | Eingangsgrenze, Verzögerungsausrichtung, vier kontextabhängige G4-Zeugen und G4 ∧ G6 | `LR-0036` |
| `Research.Model.RecruitedForecastGrowth` | Exakter Quellzeitbereich, beschränkte Afferenzbildung und lineares Kontaktbudget | `LR-0037` |
| `Research.Model.RecruitedForecastReplacement` | Wiederholte Konkurrenzbeobachtung, Erhalt der Kontaktquote und unveränderter Pfade | `LR-0038` |
| `Research.Model.RecruitedUniqueCover` | Erzwungene Stützen, exakte Charakterisierung der eindeutigen Abdeckung und überlappender G7-Zeuge | `LR-0039` |
| `Research.Model.RecruitedContextualCover` | Kontextbindung, Koinzidenz und kontextabhängige Abdeckung überlappender Eingaben | `LR-0040` |
| `Research.Model.RecruitedContinualCover` | Speicherung nach Fensterschluss, Erhalt alter Stützen und kontextabhängige Auswahl bei Weiterlernen | `LR-0041` |
| `Research.Model.RecruitedSaturatedCover` | Erhalt der Kontaktzahl, Bestätigung und reversible Rekombination bei vollem Pool | `LR-0042` |
| `Research.Model.RecruitedPoolScaling` | Stornierungsäquivalenz und Projektion auf unabhängige Pools | `LR-0043` |
| `Research.Model.RecruitedLearnedRelay` | Laufzeiterwerb aus Nutzreizen und Bedingungen für eine doppelte Bindung | `LR-0044` |
| `Research.Model.RecruitedExclusiveRelay` | Fensterrand, Erhalt bei konkurrierenden Beobachtungen und bestätigter Rückwechsel | `LR-0045` |
| `Research.Model.RecruitedRelayExchange` | Kapazitätsgrenze, Belegung im Tauschzyklus und blockierte Kette | `LR-0046` |
| `Research.Model.RecruitedRelayCycle` | Volle Umlaufbahn, fehlende Freigabe und unabhängige Domänen | `LR-0047` |
| `Research.Model.RecruitedRelayFeedback` | Koinzidenz, Fensterrand und Wirkung der gerichteten Unterbrechungen | `LR-0048` |
| `Research.Model.RecruitedPrefixFeedback` | Unterschwelligkeit, Zerfallsschranke und Gültigkeit des Laufzeitrasters | `LR-0049` |
| `Research.Model.RecruitedAmbiguousFeedback` | Mehrdeutigkeit erhält den Altpfad, Stille senkt das Gewicht, eindeutige Beobachtung erlaubt erneuten Wechsel | `LR-0050` |
| `Research.Model.RecruitedSharedSlotCycle` | Zulässige Teilzyklen, konservativer Aufschub und Auflösung nach einseitigem Widerruf | `LR-0051` |
| `Research.Model.RecruitedRankedSlotCycle` | Gleichstand, Vorrang bei strikter Evidenz und Kapazitätsprüfung | `LR-0052` |
| `Research.Model.PaddleBall` | Kontaktgewinn durch horizontale Aktionen und Begrenzung der Bewegung | `LR-0053` |
| `Research.Model.PaddlePlasticity` | Bedingte Mechanismenkontraste und Vorzeichen konsistenter oder gemischter Effekte | `LR-0054` |
| `Research.Model.PaddleForecast` | Horizont, zeitlicher Versatz und getrennte Kontakte aus gleicher Ansicht | `LR-0055` |
| `Research.Model.PaddleMotor` | Inverse Zuordnung, zeitlicher Motorpfad und Abbau alter Bindungen | `LR-0056` |

## Satzregister

### Rahmen — `LR-0001`

| Satz | Art | Annahmen |
|---|---|---|
| `Research.abs_sub_le_sum` | Hilfssatz | — |
| `Research.System.runFrom` / `run` | Definition | — |
| `Research.System.run_nil`, `run_cons`, `run_append`, `run_singleton` | Rechenregeln | — |
| `Research.System.Reachable` / `System.ReachableFrom` | Definition | A3 |
| `Research.System.reachable_run` | Lemma | — |
| `Research.System.reachable_initial` | Lemma | — |
| `Research.System.reachable_advance` | Lemma | — |
| `Research.System.LocalRule` | Definition | A6 |

### Sollzustände — `LR-0002`

| Satz | Art |
|---|---|
| `Research.System.Separates`, `Research.System.CloserTo` | Definition |
| `Research.G0` | Definition |
| `Research.G0.local_step` | Satz (Erhaltung von G0) |
| `Research.G1` … `Research.G7` | Definition |
| `Research.Acquisition`, `Retention`, `Selectivity`, `Stability`, `Locality` | Definition |

### Notwendige Bedingungen — `LR-0004`

| Satz | Art | Annahmen |
|---|---|---|
| `Research.G0_G1_gap_le` | Notwendigkeit | — |
| `Research.G0_G2_gap_le` | Notwendigkeit | — |
| `Research.G0_G5_gap_le` | Notwendigkeit | — |
| `Research.G0_local_update_bound` | Notwendigkeit | — |
| `Research.G0_local_readout_bound` | Notwendigkeit | — |
| `Research.G4_reading_bound` | Notwendigkeit | A4 |
| `Research.G2_requires_reachable_change` | Notwendigkeit | A3 |
| `Research.Locality_no_cross_talk` | Notwendigkeit | A6 |
| `Research.Locality_update_determined` | Notwendigkeit | A6 |
| `Research.constant_response_no_G1` | Unmöglichkeit | — |
| `Research.frozen_memory_no_G2` | Unmöglichkeit | — |

### Abhängigkeiten — `LR-0006`

| Satz | Art |
|---|---|
| `Research.G5_implies_G2` | Abhängigkeit |
| `Research.G5_implies_G1` | Abhängigkeit |
| `Research.G3_implies_G1` | Abhängigkeit |
| `Research.G3_implies_G2_exists` | Abhängigkeit |
| `Research.G4_implies_G1` | Abhängigkeit |
| `Research.G6_implies_G1` | Abhängigkeit |
| `Research.G7_implies_G1` | Abhängigkeit |
| `Research.dependencyEdges` | Definition (8 Kanten) |
| `Research.dependencyEdges_acyclic` | Azyklizität |

### Gegenbeispiele — `LR-0003`

| Satz | Art |
|---|---|
| `Research.rigidSystem`, `brittleSystem`, `growingSystem` | Definition |
| `Research.rigid_not_G1`, `rigid_not_G2` | Widerlegung |
| `Research.rigid_is_stable` | Gegenbeweis-Abgrenzung |
| `Research.brittle_not_G2` | Widerlegung |
| `Research.growing_not_G0` | Widerlegung |
| `Research.uniform_update_no_selectivity` | Widerlegung |

### Zwei-Assoziations-Modell — `LR-0005`

| Satz | Art | Annahmen |
|---|---|---|
| `Research.Tam.Params.Valid`, `Research.Tam.Params.gap` | Definition | A1 |
| `Research.Tam.clamp_lt_self` | Hilfssatz | — |
| `Research.Tam.State.Inv` | Invariante | A1 |
| `Research.Tam.drive_pos`, `Research.Tam.advance_inv`, `Research.Tam.initial_inv` | Invariante | A1 |
| `Research.Tam.inv_reachable` | Invariante über alle Reizfolgen | A1 |
| `Research.Tam.mem_le`, `readout_le`, `respond_le` | Schranken | A1 |
| `Research.Tam.run_a`, `run_b` | Zustandsübergänge | A1 |
| `Research.Tam.run_ab_wA_lt` | **Unmöglichkeit** (Erhaltung scheitert) | A1, ¬A2 |
| `Research.Tam.run_ab_wA_ge` | **Erhaltung** | A1, A2 |
| `Research.Tam.tam_locality` | Lokalität | A6 |
| `Research.Tam.milestone_two_association` | **Existenz / Meilenstein** | A1, A2 |
| `Research.Tam.milestone_concrete` | Meilenstein (konkretes Parameterset) | A1, A2 |

### Weiche Landung — `LR-0008`

| Satz | Art | Annahmen |
|---|---|---|
| `Research.Tam.softStepUp_pos` | Hilfssatz | — |
| `Research.Tam.softUpdate_up`, `softUpdate_down` | Richtung | — |
| `Research.Tam.softUpdate_progress` | Fortschritt | — |
| `Research.Tam.softUpdate_mono` | Monotonie | — |
| `Research.Tam.softUpdate_lt_max` | **Unmöglichkeit** (Schranke nicht erreichbar) | — |
| `Research.Tam.softBounds`, `advanceSoft_bounds` | Schrankenerhaltung | A1 |
| `Research.Tam.inv_reachable_soft`, `mem_le_soft`, `respond_le_soft` | Invarianten | A1 |
| `Research.Tam.soft_stability` | G0 | A1 |
| `Research.Tam.run_a_soft`, `run_b_soft` | Zustandsübergänge | A1 |
| `Research.Tam.run_ab_wA_ge_soft` | Erhaltung | A1, A2 |
| `Research.Tam.soft_locality` | Lokalität | A6 |
| `Research.Tam.soft_milestone` | **Meilenstein mit der Produktivregel** | A1, A2 |

### Brücke zur Bibliothek — `LR-0009`

| Satz | Art | Annahmen |
|---|---|---|
| `NERVALink.decayFactor_range` | Schranke | A7 |
| `NERVALink.decayFactor_mono` | Monotonie | A7 |
| `NERVALink.decayFactor_half` | exakte Halbwertszeit | A7 |
| `NERVALink.hard_clamp_quantizes` | Eigenschaft des Klemm-Schritts | — |
| `NERVALink.soft_landing_distinguishes` | Trennschärfe der weichen Landung | — |
| `NERVALink.soft_landing_never_reaches_bound` | Unmöglichkeit | — |
| `NERVALink.soft_landing_preserves_bounds` | Schrankenerhaltung | — |
| `NERVALink.soft_landing_no_drive` | Nicht-Beeinträchtigung | — |

### Sequenzieller Nachweis — `LR-0010`

| Satz | Art | Annahmen |
|---|---|---|
| `Research.Tam.respA_eq_mem0`, `respB_eq_mem1` | Abruf | — |
| `Research.Tam.initial_wA`, `initial_wB` | Anfangszustand | — |
| `Research.Tam.run_a_wA`, `run_a_wB` | Zustandsübergänge | A1 |
| `Research.Tam.run_ab` | **Sequenz** (A und B aus *einer* Lernhistorie) | A1 |
| `Research.Tam.run_ab_traceA`, `run_ab_traceB`, `run_ab_drive` | Spuren und Antrieb | A1 |
| `Research.Tam.run_ab_wB_ge` | Erhaltung des zweiten Kanals | A1, A2 |
| `Research.Tam.milestone_joint` | **Meilenstein**: Erwerb *beider* Assoziationen, Erhaltung von A nach B, Selektivität | A1, A2 |
| `Research.Tam.milestone_joint_superposition` | gemeinsamer Abruf | A1, A2 |
| `Research.Tam.milestone_joint_retrieval_separable` | **Trennschärfe** des Abrufs | A1, A2 |
| `Research.Tam.milestone_joint_concrete` | Meilenstein (konkretes Parameterset) | A1, A2 |

Die Prädikate `Research.ScaleRelative`, `Research.JointAcquisition` und
`Research.RetrievalSeparable` in `Research.Goals` sind die zugehörigen
Spezifikationen. `ScaleRelative` bindet die Erfolgsschwelle an eine
Referenzskala — damit sind die Meilenstein-Klauseln nicht mehr durch
beliebig kleine Verbesserungen erfüllbar.

### Erhaltungshorizont — `LR-0011`

| Satz | Art | Annahmen |
|---|---|---|
| `Research.Tam.abSeq` | Definition (Zustandsfolge) | — |
| `Research.Tam.abSeq_eq_run`, `runList_eq_runFrom`, `runList_replicate_succ`, `abSeq_succ` | Rechenregeln | — |
| `Research.Tam.abSeq_traceA`, `abSeq_preA` | Spurform | A1 |
| `Research.Tam.abSeq_inv` | Invariante über der Folge | A1 |
| `Research.Tam.abSeq_pressure_nonneg`, `abSeq_pressure_neg` | Vorzeichen des Depressionsdrucks | A1 |
| `Research.Tam.abSeq_wA_decreases` | `wA` fällt, sobald der Druck negativ ist | A1 |
| `Research.Tam.exists_n_trace_below` | die Spur unterschreitet `theta` | A1, **A9** |
| `Research.Tam.retention_horizon` | **Erhaltungshorizont** | A1, A9 |
| `Research.Tam.depression_pos` | der Depressionsdruck ist strikt positiv | A1, A9 |
| `Research.Tam.abSeq_pressure_le` | quantitative Druckabschätzung | A1, A9 |
| `Research.Tam.abSeq_wA_step` | Schrittformel | A1 |
| `Research.Tam.exists_N_trace_le_half` | die Spur halbiert sich | A1, A9 |
| `Research.Tam.abSeq_wA_bound`, `abSeq_wA_zero` | `wA` fällt auf null | A1, A9 |
| `Research.Tam.NoDurableRetention` | Definition | — |
| `Research.Tam.tam_no_durable_retention_A` | **Unmöglichkeit dauerhafter Speicherung** | A1, A9 |

### Kanalkopplung — `LR-0012`

| Satz | Art | Annahmen |
|---|---|---|
| `Research.Tam.State.deltaA`, `deltaB` | Definition (Lerndruck je Kanal) | — |
| `Research.Tam.State.updateA`, `updateB` | Definition (begrenzte Aktualisierung) | — |
| `Research.Tam.advance_wA_eq`, `advance_wB_eq`, `updateA_eq`, `updateB_eq` | Zustandsübergänge | — |
| `Research.Tam.drive_mono_wB` | Antrieb monoton in `wB` | — |
| `Research.Tam.drive_strict_wB` | Antrieb **streng** monoton in `wB` | — |
| `Research.Tam.delta_mono_wB`, `delta_strict_wB` | Lerndruck monoton | — |
| `Research.Tam.deltaA_mono_wB`, `deltaA_strict_wB` | Lerndruck von A reagiert auf `wB` | — |
| `Research.Tam.clamp_mono`, `updateA_mono`, `updateA_strict` | Aktualisierung monoton | — |
| `Research.Tam.UpdateCoupled` | Definition | — |
| `Research.Tam.milestone_delta_a` | konkrete Kopplungsrechnung | — |
| `Research.Tam.milestone_update_coupled` | **Gegenbeispiel**: `wA` ändert sich mit `wB` | — |
| `Research.Tam.milestone_channel_dependent` | das TAM erfüllt `ChannelIndependence` **nicht** | — |
| `Research.Tam.locality_not_sufficient` | **`Locality` ist nicht hinreichend** | A6 |

## Zertifizierung

Die abgeschlossenen Beweise sind von Lean geprüft. Zur Kontrolle:

```bash
cd NERVA_lean
lake build                       # beide Bibliotheken
./check.sh                       # zusätzlich: keine 'sorry'/'admit'
lake env lean                    # #print axioms Research.Tam.soft_milestone
```
