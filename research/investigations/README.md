# Untersuchungen

Jede begonnene oder abgeschlossene Untersuchung des Forschungsbereichs erhält
eine eindeutige ID `LR-####` und einen Bericht. Referenzuntersuchungen liegen
unter [`reference/reports/`](../../reference/reports/). Die Lean-Module
enthalten die formalen Aussagen und Beweise.

## Index

| ID | Titel | Sollzustände | Modul | Zustand |
|---|---|---|---|---|
| `LR-0001` | Der mechanismusunabhängige Rahmen | alle | `Research.Framework` | abgeschlossen |
| `LR-0002` | Die Spezifikation von G0–G7 | alle | `Research.Goals` | abgeschlossen |
| `LR-0003` | Gegenbeispiele: welche Systeme die Ziele *nicht* erfüllen | alle | `Research.Counterexamples` | abgeschlossen |
| `LR-0004` | Notwendige Bedingungen der Sollzustände | G0–G7 | `Research.Necessary` | abgeschlossen |
| `LR-0005` | Der erste Meilenstein: zwei Assoziationen | G0, G1, G2, G3, G5 | `Research.Model.TwoAssociation` | abgeschlossen |
| `LR-0006` | Abhängigkeiten zwischen den Sollzuständen | alle | `Research.Dependencies` | abgeschlossen |
| [`LR-0007`](LR-0007.md) | Stärkeres G1 und die Bindung der Schwellen | G1, G6 | `Research.GoalsStrong` | Implikation und Gegenbeispiele geprüft, Messskala offen |
| `LR-0008` | Übertragung des Meilensteins auf die weiche Landung | G0, G2, G3, G5 | `Research.Model.SoftLanding` | abgeschlossen |
| `LR-0009` | Die Brücke zur Bibliotheksverifikation | G0, G2 | `Research.NERVALink` | abgeschlossen |
| `LR-0010` | Sequenzieller Erwerb und gemeinsamer Abruf | G1, G2, G3, G5 | `Research.Model.Sequential` | abgeschlossen |
| `LR-0011` | Der Erhaltungshorizont: unausweichliches Vergessen | G2, G5 | `Research.Model.Horizon` | abgeschlossen |
| `LR-0012` | Die Kopplung der Lernkanäle | G3, G5 | `Research.Model.Coupling` | abgeschlossen |
| [`LR-0013`](../../reference/reports/LR-0013.md) | Endliche Free-Energy-Referenz | G4 als Vergleichsperspektive | `Reference` | abgeschlossen für feste Beobachtungen |
| [`LR-0014`](../../reference/reports/LR-0014.md) | Free Energy und weiche Gewichtsaktualisierung | G0, G4 als Vergleichsperspektive | `NERVAKnowledge.NERVAComparison` | begonnen, Einzelregel geprüft |
| [`LR-0015`](LR-0015.md) | STDP, Wettbewerb und Homöostase im selben Zeitstapel | G0, G2, G5 | `Research.Model.Combined` | begonnen, Einzelzelle mit Pool geprüft |
| [`LR-0016`](LR-0016.md) | 4×8×4-Netz mit lokaler Rekrutierung | G0, G1, G3 | `Research.Model.RecruitedNetwork` | Spezialisierung im disjunkten Fall bewiesen |
| [`LR-0017`](LR-0017.md) | Nativer Teilreizabruf und externe Vorhersagepartition | G1, G3, G4 | `Research.Model.RecruitedEvaluation` | für die definierte Testumwelt bewiesen |
| [`LR-0018`](LR-0018.md) | Interferenz der Überlappung und Erhalt durch lokalen Abgleich | G2, G5 | `Research.Model.RecruitedProtection` | Erhalt und weiterer Erwerb im diskreten Modell bewiesen |
| [`LR-0019`](LR-0019.md) | Native Rust-Versuche mit abgetrennten Auswertungsproben | G2, G3, G5 | `recruited_native_protected` | Abruf und Erhalt im synchronen 4×8×4-Modell mit Kontrollgruppen bestätigt |
| [`LR-0020`](LR-0020.md) | Lokales Koinzidenzfenster für zeitversetzte Spikes | G2, G3, G5 | `Research.Model.RecruitedTiming` | Fenstergrenze formalisiert und nativer Erhalt mit Spike-Versatz geprüft |
| [`LR-0021`](LR-0021.md) | Depression, Homöostase und numerischer Gewichtserhalt | G0, G2, G5 | `Research.Model.RecruitedRegulation` | Untergrenze bewiesen, Erhalt und Verlust bei unterschiedlichen Dosen gemessen |
| [`LR-0022`](LR-0022.md) | Lokales Wachstum, Pruning und Nutzenevidenz für stumme Afferenzen | G0, G2, G3, G5 | `Research.Model.RecruitedDevelopment` | Mischreizverlust reproduziert und lokales Gegenstück im nativen Netz geprüft |
| [`LR-0023`](LR-0023.md) | Kapazitätsgrenzen, Skalierung und Haltedauer lokaler Nutzenspuren | G0, G2, G3, G5 | `Research.Model.RecruitedScaling` | Formale Kapazität und native Skalierung bis 256 Zellen geprüft |
| [`LR-0024`](LR-0024.md) | Gemeinsame Formation und Probezeit bei verschachtelten Reizen | G0, G2, G3, G5 | `Research.Model.RecruitedInterleaving` | Strukturelle Voraussetzungen bewiesen und verschachtelter Erwerb bis 256 Zellen gemessen |
| [`LR-0025`](LR-0025.md) | Spike-gesteuerte Strukturentwicklung und gemeinsame Wiederbesuche | G1, G2, G3, G5 | `Research.Model.RecruitedDevelopmentClock` | Lokale Zeitbedingungen bewiesen. Gleichwertiger Abruf für beide Auslöser gemessen. Wechselwirkung mit Wiederbesuchen bleibt größenabhängig. |
| [`LR-0026`](LR-0026.md) | Afferenzbudget bei gemeinsamen Wiederbesuchen | G0, G3, G5 | `Research.Model.RecruitedAfferentBudget` | Lokale Graduntergrenze bewiesen. Vollständiger Erhalt und Erwerb in den beiden größten Netzen gemessen. |
| [`LR-0027`](LR-0027.md) | Gelernter Vorrang für geteilte Teilreize | G1, G3, G5 | `Research.Model.RecruitedPriority` | Vier Abruffehler behoben. Vollständiger Erhalt in allen 30 Läufen mit gelerntem Vorrang. |
| [`LR-0028`](LR-0028.md) | Erwerb aus einer von Beginn an gemischten Reizfolge | G1, G2, G3, G5 | `recruited_native_cold`, `Reference.FiniteReadout.class_count_le_output_count` | 63 Vollreize aus leerem Synapsengraph gelernt und nach 120 Sekunden selektiv abrufbar. |
| [`LR-0029`](LR-0029.md) | Native Spike-gesteuerte Strukturentwicklung | G0, G2, G3, G5 | `Research.Model.RecruitedDevelopmentBatch` | 260 Vergleichsläufe mit identischen Metriken und Laufdetails. |
| [`LR-0030`](LR-0030.md) | Lokale Konsolidierung nach späterer positiver Bestätigung | G2, G5 | `Research.Model.RecruitedConsolidation` | 63 Vollreize bis 900 Sekunden erhalten. Pruning nach ausreichend langer Inaktivität im Rust-Test geprüft. |
| [`LR-0031`](LR-0031.md) | Weiterer Erwerb nach 900 Sekunden Reizpause | G2, G3, G5 | `Research.Model.RecruitedLateLearning` | 60 alte Ausgänge erhalten und drei neue belegt. Die späte Einfrierkontrolle belegt keine neuen Ausgänge. |
| [`LR-0032`](LR-0032.md) | Native Ein-Schritt-Vorhersage bei gelernten Reizfolgen | G3, G4 | `Research.Model.RecruitedForecast` | Zeitfenster bewiesen und selektive Frühausgabe für die geprüften Folgen gemessen. |
| [`LR-0033`](LR-0033.md) | Lokale Anpassung an wechselnde Reizfolgen | G4, G5 | `Research.Model.RecruitedForecastAdaptation` | Umkehr und Rückwechsel durch lokale Bestätigung und Depression geprüft. |
| [`LR-0034`](LR-0034.md) | Generalisierung und Abweisung untrainierter Sensorpaare | G3, G6 | `Research.Model.RecruitedGeneralization` | G6-Zeuge im diskreten Modell und native Abdeckungskontrollen bis 256 Zellen. |
| [`LR-0035`](LR-0035.md) | Rekombination disjunkter gelernter Reize | G7 | `Research.Model.RecruitedRecombination` | G7-Zeuge, native Superposition bis 256 Zellen und Gegenbeispiel mit überlappenden Stützen. |
| [`LR-0036`](LR-0036.md) | Kontextabhängige Vorhersage und Zeittransfer | G4, G6 | `Research.Model.RecruitedContextPrediction` | G4 ∧ G6 im selben Modell, native Frühantworten auf vier Folgen bis 320 Zellen. |
| [`LR-0037`](LR-0037.md) | Lokal bestätigte Formation von Vorhersagepfaden | G4, G6 | `Research.Model.RecruitedForecastGrowth` | Zeitindex und Kontaktbudget bewiesen, native Kontextfolgen bis 1.280 Zellen und direkter Lasttest mit 300.000 Zellen. |
| [`LR-0038`](LR-0038.md) | Selektives Umlernen unter voller Kontaktquote | G4, G5 | `Research.Model.RecruitedForecastReplacement` | Ersatz bei wiederholter lokaler Evidenz, Erhalt unveränderter Folgen und Wechsel mit Rückwechsel. |
| [`LR-0039`](LR-0039.md) | Rekombination überlappender Reize | G7 | `Research.Model.RecruitedUniqueCover` | Charakterisierung der eindeutigen irredundanten Abdeckung, G7-Zeuge und native Prüfung bis 256 Zellen. |
| [`LR-0040`](LR-0040.md) | Kontextabhängige Rekombination | G7 | `Research.Model.RecruitedContextualCover` | Kontextbindung und Zeitfenster bewiesen, kausaler Abruf bis 352 Zellen. |
| [`LR-0041`](LR-0041.md) | Rekombination bei laufender Plastizität | G5, G7 | `Research.Model.RecruitedContinualCover` | Fensterabschluss und Erhalt formalisiert, Erwerb und gleichzeitiger Abruf bis 352 Zellen. |
| [`LR-0042`](LR-0042.md) | Selektives Umlernen bei vollem Pool | G5, G7 | `Research.Model.RecruitedSaturatedCover` | Reversibler Kontaktwechsel bei vollständiger Belegung und unveränderter Rekombination bis 368 Zellen. |
| [`LR-0043`](LR-0043.md) | Simultane lokale Kontaktwechsel | G5, G7 | `Research.Model.RecruitedPoolScaling` | Äquivalenz der Sammelstornierung und CPU-Nachweis bis 306.000 Zellen. |
| [`LR-0044`](LR-0044.md) | Gelernte Relaislaufzeiten | G4, G5, G7 | `Research.Model.RecruitedLearnedRelay` | Erwerb aus Nutzreizen und kausal geprüfte Doppelbindung bis 352 Zellen. |
| [`LR-0045`](LR-0045.md) | Stabile Relaisbindung bei laufendem Abruf | G5, G7 | `Research.Model.RecruitedExclusiveRelay` | Fensterschluss, stabiler Abruf und bestätigte reversible Umleitung bis 352 Zellen. |
| [`LR-0046`](LR-0046.md) | Bestätigter Relaiswechsel bei voller Kontaktquote | G5, G7 | `Research.Model.RecruitedRelayExchange` | Hin- und Rücktausch nach getrennt bestätigten Beobachtungen bis 352 Zellen. |
| [`LR-0047`](LR-0047.md) | Rotation dreier voller Relaisplätze | G5, G7 | `Research.Model.RecruitedRelayCycle` | Native Hin- und Rückrotation, Erhalt der Ausgänge und CPU-Ring mit messbaren Domänenübergängen. |
| [`LR-0048`](LR-0048.md) | Lernen über gerichtete Rückkopplung | G5, G7 | `Research.Model.RecruitedRelayFeedback` | Native Hin- und Rückwirkung mit drei kausalen Kontrollen bis 416 Zellen. |
| [`LR-0049`](LR-0049.md) | Relaisfeedback mit Präfixspur | G4, G5, G7 | `Research.Model.RecruitedPrefixFeedback` | Rohpräfixe treiben den Lernmarker mit Zeitversatz und kausalen Kontrollen. |
| [`LR-0050`](LR-0050.md) | Abrufschutz bei widersprüchlichen Nachbarspikes | G1, G5, G7 | `Research.Model.RecruitedAmbiguousFeedback` | Erhalt des aktiven Altpfads mit späterem Umlernen bis 375 Zellen. |
| [`LR-0051`](LR-0051.md) | Konkurrierende Tauschzyklen an einem voll belegten Relais | G5, G7 | `Research.Model.RecruitedSharedSlotCycle` | Aufschub beider Zyklen und nativer Wechsel nach lokaler Rücknahme. |
| [`LR-0052`](LR-0052.md) | Evidenzabhängiger Tausch bei konkurrierenden Relaiszyklen | G5, G7 | `Research.Model.RecruitedRankedSlotCycle` | Umschaltung bei strikter lokaler Evidenz, Warteschritt bei Gleichstand und Erhalt des nativen Abrufs. |
| [`LR-0053`](LR-0053.md) | Geschlossene Schläger-Ball-Welt | G4, G5 | `Research.Model.PaddleBall` | Native Aktion verändert beobachtete Kollision und Flugbahn. |
| [`LR-0054`](LR-0054.md) | Mechanismen der Motorreduktion und populationsbegrenzte Homöostase | G4, G5 | `Research.Model.PaddlePlasticity` | Vollständiger Schaltvergleich und Wiedergewinn motorischer Ausgaben auf derselben Physik. |
| [`LR-0055`](LR-0055.md) | Native Bildvorhersage und Abfangen im Schläger-Ball-Feld | G4, G5 | `Research.Model.PaddleForecast` | Unterscheidung der Richtung bei gleicher aktueller Ansicht und kausale Bewegung vor dem ersten Kontakt. |
| [`LR-0056`](LR-0056.md) | Lokal gelernte Motorports beim Ballabfangen | G4, G5 | `Research.Model.PaddleMotor` | Normales und vertauschtes Layout sowie Umlernen im laufenden Netz. |
| [`LR-0059`](LR-0059.md) | Identifizierbarkeit von Zeichen und Wirkungen | G1, G2, G3, G4, G6 | `Research.Model.Grounding` | Informationsgrenzen und synthetische Gegenbeispiele geprüft. Der empirische Transfer bleibt offen. |
| [`LR-0060`](LR-0060.md) | Eigene Einzeltasten, Kontext und Porttausch | G1–G7 | `Research.Model.PairedMotor` | Paargrenze und notwendige Abdeckung bewiesen. Im Idealfall ist die Schwelle scharf. |
| [`LR-0061`](LR-0061.md) | Gemeinsamer Erwerb, Erhalt und Korrektur | G0–G20 | `Research.Integration.JointReachability` | Parametergrenze und Referenzfälle bewiesen, Gesamtnetz offen |
| [`LR-0062`](LR-0062.md) | Jede Angabe einer Antwort einmal auswählen | G7, G8 | `Research.Model.ResponseMemory` | Scharfe Grenze der Hemmung bewiesen, Rollentreue offen |
| [`LR-0063`](LR-0063.md) | Wann gehört eine Antwort zur richtigen Frage? | G6, G7, G13 | `Research.Model.EventMemory` | Scharfe Störgrenze für endliche Zuordnungen bewiesen, Dreierfehler in Messdaten geprüft |
| [`LR-0064`](LR-0064.md) | Wann verbessert die zweite Wahl eine Antwort? | G6, G18, G19 | `Research.Model.RevisionMemory` | Schadensfreie Grenze und endliche Quoten bewiesen, Erhalt im Test begrenzt |
| [`LR-0065`](LR-0065.md) | Welche Antworten lohnen eine Ausgabe und wann schützt ein zweiter Speicher? | G6, G18, G19 | `Research.Model.SupportMemory` | Freigabe bei gleichem Umfang und Grenze der Bereichswahl bewiesen, zwei Textsorten geprüft |
| [`LR-0066`](LR-0066.md) | Absatzwahl und eindeutige Eingriffe auf Operanden | G6, G18, G19 | `Research.Model.QuantityMemory` | Grenzen bewiesen, beide Testmengen und 768 Eingriffe nachgerechnet |
| [`LR-0067`](LR-0067.md) | Erwerb zweier Randrollen und Wechsel des Abstands | G6, G7, G9, G11, G13 | `Research.Integration.LearnedBinding` | Sechs Vorführungen und Grenze lokaler Fenster bewiesen |
| [`LR-0068`](LR-0068.md) | Erreichbarkeit, Gruppenstabilität und selektive Ausfälle | G6, G20 | `Research.Model.Regionalization` | Bedingte Garantien bewiesen, Eingriffe in 320 Netzen nachgerechnet |
| [`LR-0070`](LR-0070.md) | Verzögerter Abruf und Übertragung zwischen Gruppen | G2, G6, G20 | `Research.Model.RegionalRecall` | 31 Sätze geprüft, 72 Netzantwortserien und sechs Endzustände nachgerechnet |
| [`LR-0071`](LR-0071.md) | Ansichten, Wirkungskonkurrenz und Erhalt | G0–G8, G10–G12, G16, G18, G20 | `Research.Generalization` | 55 Sätze und Gegenbeispiele, Abgleich mit Debian und homogenem Gewebe |
| [`LR-0072`](LR-0072.md) | Überlappende Vorräte, Rückwege und Zeitpunkt des Abrufs | G0–G6, G12, G20 | `Research.Tissue` | 32 Sätze geprüft, Abgleich mit wachsenden Geweben und Debian |
| [`LR-0073`](LR-0073.md) | Sensorische Auflösung, Rückkopplung und Weiterlernen | G0–G7, G10, G12, G13, G18, G20 | `Research.Perception` | 38 Sätze geprüft, Abgleich mit Debian |
| [`LR-0074`](LR-0074.md) | Neuronale Dimensionierung und regionale Abhängigkeiten | G0–G8, G10, G12, G13, G18, G20 | `Research.Scaling` | 81 Sätze geprüft, Zeitvergleich wiederholt, Größenprognose verfehlt |
| [`LR-0075`](LR-0075.md) | Zeit, Koinzidenz und Neuerwerb | G0–G6, G20 | `Research.Temporal` | 24 Sätze geprüft, E09b negativ, Erwerb und Vorhersage im Vier-Zellen-Modell geprüft |
| [`LR-0076`](LR-0076.md) | Räumliche Allometrie und bedingte Regionsbeziehungen | G0, G1, G4, G6, G20 | `Research.Allometry` | 30 Sätze geprüft, primärer Pilotvergleich im Deckeneffekt |
| [`LR-0077`](LR-0077.md) | Räumliche Entwicklung und lokale Ressourcen | G0–G6, G20 | `Research.AESM` | 70 Sätze geprüft, primäres Erwerbskriterium verfehlt, Schranken für stille Tochterzellen |
| [`LR-0078`](LR-0078.md) | Selektivität im Verlauf und schwache Startkontakte | G0, G2, G4, G5, G20 | `Research.Selectivity` | 50 Sätze geprüft, 1476 Sitzungen abgeglichen, gemeinsamer Erwerb durch Tausch offen |
| [`LR-0079`](LR-0079.md) | Ortsfeste Entwicklung und Mustertrennung | G0, G1, G2, G4, G5, G6, G13, G20 | `Research.Regulation` | 78 Sätze geprüft, 35.836 Antwortpaare abgeglichen, primäres Hemmungskriterium verfehlt |
| [`LR-0080`](LR-0080.md) | Fortgesetzter Erwerb und gleichzeitiger Abruf | G1, G2, G5, G12 | `Research.Ladder` | 41 Sätze geprüft, 46.080 Maskenzeilen abgeglichen, Gegenbeispiel zur Verkettung |
| [`LR-0081`](LR-0081.md) | Zellzahl, Eingangsgrad und Verkettungstiefe | G0, G1 | `Research.LinkStudy` | 39 Sätze geprüft, exakte Stichproben und Schwellengrenzen |
| [`LR-0082`](LR-0082.md) | Überlappung, private Träger und Stimulationsstärke | G1, G6 | `Research.LinkStudy` | 20 Sätze geprüft, scharfe Auslassungsgrenze und Gegenbeispiele |
| [`LR-0083`](LR-0083.md) | Streuung der Leitungszeiten und Auslesefenster | G1, G5 | `Research.LinkStudy` | 25 Sätze geprüft, Zeitgrenzen und Fehlerfortpflanzung |
| [`LR-0084`](LR-0084.md) | Lokale Stabilisierung und sensorimotorische Exploration | G0–G5, G12–G14, G18 | `Research.LocalDynamics` | 103 Sätze, 25 Kleinsttests und 903 gültige Kontaktlisten geprüft |
| [`LR-0085`](LR-0085.md) | NDM-0 im fortgesetzten Lauf | G0–G3, G5, G12, G14 | `Research.Integrated` | 18 Sätze und 14 Kleinsttests geprüft |
| [`LR-0086`](LR-0086.md) | Erfahrungsabhängige Handlungsauswahl und Baby-0 | G0–G5, G12–G14, G18 | `Research.ActionChoice` | 82 Sätze und 34 Kleinsttests geprüft |
| [`LR-0087`](LR-0087.md) | NDM-2, kontextabhängige Erfahrung und Stabilität | G0–G6, G12–G14, G18, G20 | `Research.Conditioning` | 142 Sätze, 46 Modelltests und getrennte Zählprüfung |
| [`LR-0088`](LR-0088.md) | Rezeptoradaptation und räumlicher Kontrast | G0, G1 | `Research.Perception.SensoryAdaptation` | 20 Sätze und 9 Modelltests, separates empirisches Desktop-Kriterium |
| [`LR-0089`](LR-0089.md) | Weiterleitung bei gleichem Zell- und Kontaktbudget | G0, G1 | `Research.Perception.RelayTransfer`, `RelaySymmetry`, `RelayAdaptation` | 47 Sätze und 22 Modelltests |
| [`LR-0090-A`](LR-0090-A.md) | Laterale Hemmung und Erhalt schwacher Signale | G0–G2 | `Research.Perception` · `LateralPools`, `LateralField`, `LateralReserve`, `LateralSeparation`, `LateralRecall` | 61 Sätze und 34 Modelltests |
| [`LR-0090-B`](LR-0090-B.md) | Lokale Aktivitätsregulation | G0, G1 | `Research.Perception` · `RateControl`, `RateStability`, `RateAccess` | 37 Sätze und 25 Modelltests |
| [`LR-0090-C/D`](LR-0090-C-D.md) | Ensembletrennung und kontextabhängiger Abruf | G0–G3 | `Research.Perception` · `EnsembleCompetition`, `ContextRouting` | 18 Sätze und 12 Modelltests |
| [`LR-0090-E`](LR-0090-E.md) | Adressen, beobachtete Codes und nutzbare Kapazität | G0–G2, G6 | `Research.Scaling.CapacityAudit` | 13 Sätze und 12 Modelltests |
| [`LR-0090-F`](LR-0090-F.md) | Impulsintegration, Laufzeit und robuste Schwellenauslese | G0, G1 | `Research.Perception.PulseIntegration` | 7 öffentliche Sätze und 7 Modelltests |
| [`LR-0090-G`](LR-0090-G.md) | Beobachtungssymmetrie und Laufzeitdifferenz | G0, G1 | `Research.AESM.ConductionSymmetry` | 6 Sätze und 6 Modelltests |
| [`LR-0090-H`](LR-0090-H.md) | Aktionskopie, kontrollierte Wirkungsbeobachtung, Zeitfenster und [motorische Ankunftspakete](Baby1MotorInput.md) | G4, G12 | `Research.ActionChoice.ActionCopy`, `MotorInput` | 11 Sätze und 13 Modelltests zur Aktionskopie, 7 Sätze und 6 Modelltests zum Paketeinfluss |
| [Baby-1 · Relative Rezeptorzeiten](Baby1PairedTiming.md) | Zwei Erstankünfte bei gleicher Ladung, unabhängiger und gemeinsamer Zeitfehler, passive Koinzidenz | G4, G12 | `Research.ActionChoice.PairedTiming` | 5 Sätze und 7 Modelltests |
| [Baby-1 · Doppelte Motorquoren](Baby1QuorumInterference.md) | Persistenz bei nicht abnehmender Schwellreserve und Mindestverlust rivalisierender Stimmen | G4, G5 | `Research.ActionChoice.QuorumInterference` | 5 Sätze und 3 Modelltests |
| [Baby-1 · Abdeckung eigener Handlungen](Baby1ActionExposure.md) | Beobachtungsäquivalenz bei nicht ausgeführten Handlungen und Eindeutigkeit auf besuchten Alternativen | G4, G12 | `Research.ActionChoice.Exposure` | 2 Sätze und 2 Modelltests |
| [Baby-1 · Verzögerte Gewichtsänderung](Baby1ArrivalLearning.md) | Vollständige Ankunftsfenster, beschränkte Ein-Kontakt-Dynamik und Reihenfolgeeffekte beim Umlernen | G3–G5 | `Research.ActionChoice.ArrivalLearning` | 6 Sätze und 4 Modelltests |
| [Baby-1 · Lokale Rückmeldefrist](Baby1SensoryTimeout.md) | Kontextgebundene Aktionsbremse, Verzögerung und Grenzen der Herkunftserkennung | G4, G5, G12 | `Research.ActionChoice.SensoryTimeout` | 5 Sätze und 5 Modelltests |
| [Baby-1 · Zeitlich begrenzter Wirkungsschutz](Baby1EffectProtection.md) | Beschränkte Hemmung, Ablauf von Schutzkrediten und Grenzen geteilter lokaler Spuren | G4, G5 | `Research.ActionChoice.EffectProtection` | 8 Sätze und 5 Modelltests |
| [Baby-1 · Verdeckte Endpunkte der Kamerabewegung](Baby1CameraEndpoint.md) | Mehrdeutige Vorgeschichte, quittierte Rückmeldung und alternative Kameraschritte | G4, G5 | `Research.ActionChoice.CameraEndpoint` | 8 Sätze und 7 Modelltests |
| [Baby-1 · Motorpriorität bei wiederholter Wahl](Baby1RecencyLatency.md) | Mindestverzögerung, endliche Wiederholungsschranke und räumliche Schleifen | G4, G5 | `Research.ActionChoice.RecencyLatency` | 6 Sätze und 7 Modelltests |
| [Baby-1 · Gemeinsame Merkmale bei der motorischen Freigabe](Baby1RecencySupport.md) | Exklusive Aktivität, Subtraktionsintervall und Grenzen sparsamer Codes | G4, G5 | `Research.ActionChoice.RecencySupport` | 7 Sätze und 6 Modelltests |
| [Baby-1 · Gerichtete sensorische Rückkehr](Baby1DirectedReturn.md) | Rückkehrkriterium für ausgerichtete Differenzen und Grenzen unter Projektion | G4, G5 | `Research.ActionChoice.DirectedReturn` | 6 Sätze und 5 Modelltests |
| [Baby-1 · Selektive Hemmung vor der Handlung](Baby1OpponentArbitration.md) | Entscheidungsmarge, Abklingen und Mehrdeutigkeit zusammengeführter Vorhersagen | G4, G5 | `Research.ActionChoice.OpponentArbitration` | 7 Sätze und 7 Modelltests |
| [Baby-1 · Vorhersage und Motorwahl](Baby1BalancedMotor.md) | Gleichzeitige Erregung und Gegenhemmung, Wartebereich und Laufzeitfehler | G4, G5 | `Research.ActionChoice.BalancedMotor` | 12 Sätze und 12 Modelltests |
| [Baby-1 · Monokulare Tiefeninformation durch Eigenbewegung](Baby1MonocularParallax.md) | Kalibrierte Querparallaxe, Tiefenordnung und Gegenbeispiele unter Projektion | G1, G4 | `Research.Perception.MonocularParallax` | 10 Sätze und 7 Modelltests |
| [Baby-1 · Bildverschiebung bei Kameradrehung](Baby1YawAmbiguity.md) | Verschiedene Bildgeschwindigkeiten bei gleicher Tiefe und mehrdeutige Kamerabewegung | G1, G4 | `Research.Perception.YawAmbiguity` | 4 Sätze und 4 Modelltests |
| [Baby-1 · Beidseitige Querparallaxe und Rotation](Baby1SymmetricParallax.md) | Tiefenreihenfolge für beide Bewegungsrichtungen, Drehkontrollen und Fehlermargen | G1, G4 | `Research.Perception.SymmetricParallax` | 14 Sätze und 9 Modelltests |
| [Baby-1 · Übertragene Verschiebungsweite](Baby1StepTransfer.md) | Schrittweite, Tiefenordnung und Tiefentausch bei gleichem mittlerem Bild | G1, G4 | `Research.Perception.StepTransfer` | 4 Sätze und 7 Modelltests |
| [Baby-1 · Belegte Ankunftsfenster](Baby1ArrivalBins.md) | Lokale Fensterkollisionen, exakte Zählung und Erhalt relativer Bewegungsordnung | G1, G4 | `Research.Perception.ArrivalBins` | 12 Sätze und 10 Modelltests |
| [Baby-1 · Ausbleibende Bestätigung](Baby1AbsentEvidence.md) | Beobachteter Widerspruch, unbekannter Ausgang und konkurrierende Wege | G1, G2 | `Research.ActionChoice.AbsentEvidence` | 9 Sätze und 9 Modelltests |
| [Baby-1 · Sichtbare Versatzpaare im retinalen Raster](Baby1RetinalOffset.md) | Versatzvergleich unter Translation, Sichtfenster, Korrespondenz und Richtungssignale | G1, G4 | `Research.Perception.RetinalOffset` | 12 Sätze und 8 Modelltests |

## Vorlage

Jeder Bericht folgt derselben Gliederung (SPEC §6):

1. **Forschungsfrage**
2. **Motivation**
3. **Bezug zu den Sollzuständen G0–G7**
4. **Verwendete Ausgangsdefinitionen**
5. **Annahmen und Einschränkungen**
6. **Hypothesen**
7. **Mathematische Herleitung**
8. **Lean-Definitionen und Beweise**
9. **Gegenbeispiele**
10. **Ergebnisse**
11. **Fehlgeschlagene Ansätze**
12. **Bedeutung für NERVA**
13. **Offene Fragestellungen**
14. **Empfohlene nächste Schritte**
15. **Referenzierte Quellcodeversionen**

Negative Ergebnisse werden genauso festgehalten wie positive — Abschnitt 11 ist
kein Optionalteil.

## Zustandsbegriffe

| Zustand | Bedeutung |
|---|---|
| **abgeschlossen** | die Fragestellung ist beantwortet; alle Beweise sind von Lean geprüft |
| **begonnen** | die Arbeit ist im Gange; offene Ziele sind ausdrücklich benannt |
| **offen** | nur der Plan liegt vor |
