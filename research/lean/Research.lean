/-
# NERVA Research — Wurzelmodul

Der Forschungsbereich von NERVA (`NERVA_lean/research/`) ist ein eigenständiges
Lean-Modul. Dieses Wurzelmodul führt alle Forschungsteile zusammen, damit
`lake build Research` den gesamten Bereich übersetzt und prüft.

| Modul | Inhalt |
|---|---|
| `Research.Framework` | der mechanismus-unabhängige Rahmen (System, `run`, `Reachable`, `LocalRule`) |
| `Research.Goals` | die formalen Sollzustände G0–G7 und die Meilenstein-Prädikate |
| `Research.GoalsStrong` | Trennung und Übertragung nach beliebigen Fortsetzungen |
| `Research.Cognitive.*` | Funktionale Tests G8–G20 und Referenzmodelle |
| `Research.Temporal.*` | Vorlauf, interne Integration, Paarung und neuerworbene Fälle |
| `Research.Allometry.*` | Dichte, Konnektivität, Wachstum und mathematische Regionsbeziehungen |
| `Research.AESM.*` | Lokale Ressourcen, Struktur, adaptive Laufzeiten und Gedächtnisschutz |
| `Research.Regulation.*` | Ortsfeste Entwicklung, Mustertrennung und kontrollierte Eingriffe |
| `Research.Ladder.*` | Fortgesetzter Erwerb, zeitliche Exklusivität und Kontrollarme |
| `Research.LinkStudy.*` | Grad, Überlappung, Laufzeit und verkettete Zuordnungen |
| `Research.LocalDynamics.*` | Lokale Budgets, Aktivitätsregulation und sensorimotorische Exploration |
| `Research.Integrated.*` | NDM-0, fortgesetzte Sitzungen, gemeinsame Kriterien und Exploration |
| `Research.ActionChoice.*` | NDM-1 und Baby-0, lokale Spuren, Handlungsauswahl und Größenkontrollen |
| `Research.Conditioning.*` | NDM-2, Kontextlernen, Schleifen und regionale Grenzen |
| `Research.Selectivity.*` | Lokale Konkurrenz, Identitätserhalt, Eingriffe und schwache Eingänge |
| `Research.Scaling.*` | Kapazität, Eingangsgrad, Entwicklungszeit und Ausdrucksgrenzen |
| `Research.Tissue.*` | Gewebestabilität, strukturelle Plastizität, Aktivitätsgruppen, Kommunikation und Erhalt |
| `Research.Perception.*` | Rezeptorfelder, zeitliche Selektion, lokale Regulation, Konsolidierung und Transfer |
| `Research.Generalization.*` | Invarianz, Lernfolgen, Vorhersage, Eingriffe und Grenzen der Übertragung |
| `Research.Integration.*` | Gemeinsames Lernen, Abhängigkeiten und Gegenbeispiele |
| `Research.Dependencies` | bewiesene Abhängigkeiten zwischen den Sollzuständen |
| `Research.Necessary` | notwendige Bedingungen und Unmöglichkeitsaussagen |
| `Research.Counterexamples` | explizite Gegenbeispiele zu widerlegten Hypothesen |
| `Research.Model.TwoAssociation` | das Zwei-Assoziations-Modell und der erste Meilenstein |
| `Research.Model.GuiNavigation` | Tastenwahl, gepaarte Ziele und kalibrierte Navigation |
| `Research.Model.Grounding` | Reizkollisionen, notwendige Evidenz vor der Tastenwahl und offene Übertragung |
| `Research.Model.PairedMotor` | Frühe Kontextinformation, Treffergrenze und Abdeckung vertauschter Motorports |
| `Research.Model.FastMemory` | Normierte Korrektur, Interferenz, Rückführung und probabilistische Vorhersage |
| `Research.Model.SequenceMemory` | Wortbindungen, Weiterleitung und Erhalt von Antworten |
| `Research.Model.PassageMemory` | Fortlaufende Auswahl einer Textstelle und ihrer stärksten Alternative |
| `Research.Model.PlasticMemory` | Vorübergehender Schutz, Umlernen und Überlappung der Eingänge |
| `Research.Model.DocumentMemory` | Quellenwahl, sichere Leseschranke und Restunsicherheit bei fester Lesezahl |
| `Research.Model.EditMemory` | Schutz einer Antwort und Anpassung an wechselnde Beobachtungen |
| `Research.Model.WorkingMemory` | Abruf in zwei Richtungen und Stabilität abklingender Aktivierungen |
| `Research.Model.VisualReader` | Helligkeitsübergänge, Mindestzeit einer Abschrift und Rundungsfehler |
| `Research.Model.BindingReader` | Zeitabhängige Wahl der Zitatgrenzen und Konkurrenz zwischen Quellen |
| `Research.Model.AnswerMemory` | Lesbarkeit alter und neuer Impulse mit zwei Zeitkonstanten |
| `Research.Model.CapabilityLab` | Sensorkollisionen und Grenzen getrennter Merkmalsbeiträge |
| `Research.Model.Allocation` | Lernbereitschaft, Belegung genauer Ausnahmen und kurzzeitiger Überlauf |
| `Research.Model.Clarification` | Erkennbarkeit von Fehlern, gezielte Rückfragen und Umgang mit irreführenden Hinweisen |
| `Research.Model.RoleMemory` | Kontextabhängige Korrektur von Wortrollen, Platzbedarf, Lernstabilität und kombinierter Abruf |
| `Research.Model.RoleFeedback` | Rückmeldung zwischen zwei Absichten, Stabilität der Wiederholung und exakte Schutzschwelle |
| `Research.Model.PathUpdate` | Kleinste Änderung der Kontaktpaare für zwei konkurrierende Rollenfolgen und Wirkung auf fremde Pfade |
| `Research.Model.ContextMemory` | Entscheidung über Textstellen aus mehreren Vorschlägen und ihre Rundungsgrenze |
| `Research.Model.GuiScaling` | Lernlänge, kontrollierte Versuchsreihen und Schwellenhypothese |
| `Research.Model.GuiRouting` | Abdeckung und Erhalt der visuellen Wege zur Motorik |
| `Research.GuiHomeostasis` | Verlauf des intrinsischen Stroms bei zu geringer Eingangsrate |
| `Research.Model.Sequential` | der verschärfte Meilenstein: sequenzieller Erwerb und gemeinsamer Abruf |
| `Research.Model.Horizon` | der Erhaltungshorizont: unausweichliches Vergessen im TAM |
| `Research.Model.Coupling` | die Kopplung der Lernkanäle: `Locality` ist nicht hinreichend |
| `Research.Model.Combined` | Zeitstapel mit Pair-STDP, Poolprojektion und Homöostase |
| `Research.Model.PoolProjection` | Existenz und Eindeutigkeit der gesättigten Konkurrenzprojektion |
| `Research.Model.RecruitedNetwork` | Lokales Wachstum und Konkurrenz im 4×8×4-Netz |
| `Research.Model.RecruitedEvaluation` | Native Abruf-, Erhaltungs- und Referenzprüfungen |
| `Research.Model.RecruitedProtection` | Lokaler Abgleich und Erhalt des Abrufs unter weiteren Reizen |
| `Research.Model.SoftLanding` | die Übertragung des Meilensteins auf die weiche Landung der Bibliothek |
| `Research.NERVALink` | die Brücke zur vorhandenen NERVA-Verifikation |

Siehe `research/README.md`.
-/
import Research.Framework
import Research.Tissue
import Research.Perception
import Research.Generalization
import Research.Goals
import Research.Dependencies
import Research.GoalsStrong
import Research.Integration.JointReachability
import Research.Integration.LearnedBinding
import Research.Integration.TemporalBinding
import Research.Integration.CognitiveDependencies
import Research.Integration.MechanismNecessity
import Research.Integration.RuleInteraction
import Research.Integration.Counterexamples
import Research.Cognitive.PlasticPair
import Research.Cognitive.ContextSupport
import Research.Cognitive.SpacingCollision
import Research.Scaling
import Research.Temporal
import Research.Allometry
import Research.AESM
import Research.Selectivity
import Research.Regulation
import Research.Ladder
import Research.LinkStudy
import Research.LocalDynamics
import Research.Integrated
import Research.ActionChoice
import Research.Conditioning
import Research.Necessary
import Research.Counterexamples
import Research.Model.TwoAssociation
import Research.Model.Sequential
import Research.Model.Horizon
import Research.Model.Coupling
import Research.Model.Combined
import Research.Model.RecruitedProtection
import Research.Model.RecruitedTiming
import Research.Model.RecruitedRegulation
import Research.Model.RecruitedDevelopment
import Research.Model.RecruitedScaling
import Research.Model.RecruitedInterleaving
import Research.Model.RecruitedDevelopmentClock
import Research.Model.RecruitedAfferentBudget
import Research.Model.RecruitedPriority
import Research.Model.RecruitedDevelopmentBatch
import Research.Model.RecruitedConsolidation
import Research.Model.RecruitedLateLearning
import Research.Model.RecruitedForecast
import Research.Model.RecruitedForecastAdaptation
import Research.Model.RecruitedContextPrediction
import Research.Model.RecruitedForecastGrowth
import Research.Model.RecruitedForecastReplacement
import Research.Model.RecruitedGeneralization
import Research.Model.RecruitedRecombination
import Research.Model.RecruitedUniqueCover
import Research.Model.RecruitedContextualCover
import Research.Model.RecruitedContinualCover
import Research.Model.RecruitedSaturatedCover
import Research.Model.RecruitedPoolScaling
import Research.Model.RecruitedLearnedRelay
import Research.Model.RecruitedExclusiveRelay
import Research.Model.RecruitedRelayExchange
import Research.Model.RecruitedRelayCycle
import Research.Model.RecruitedRelayFeedback
import Research.Model.RecruitedPrefixFeedback
import Research.Model.RecruitedAmbiguousFeedback
import Research.Model.RecruitedSharedSlotCycle
import Research.Model.RecruitedRankedSlotCycle
import Research.Model.PaddleBall
import Research.Model.PaddlePlasticity
import Research.Model.PaddleForecast
import Research.Model.PaddleMotor
import Research.Model.PaddleTracking
import Research.Model.PaddleIntercept
import Research.Model.PaddleRally
import Research.Model.SoftLanding
import Research.Model.GuiScaling
import Research.Model.GuiRouting
import Research.Model.Discovery
import Research.Model.FiniteLoop
import Research.Model.Observation
import Research.Model.Grounding
import Research.Model.PairedMotor
import Research.Model.FastMemory
import Research.Model.SequenceMemory
import Research.Model.PassageMemory
import Research.Model.PlasticMemory
import Research.Model.DocumentMemory
import Research.Model.ContextMemory
import Research.Model.EditMemory
import Research.Model.WorkingMemory
import Research.Model.VisualReader
import Research.Model.BindingReader
import Research.Model.AnswerMemory
import Research.Model.CapabilityLab
import Research.Model.Corroboration
import Research.Model.Allocation
import Research.Model.Clarification
import Research.Model.RoleMemory
import Research.Model.RoleFeedback
import Research.Model.PathUpdate
import Research.Model.SegmentMemory
import Research.Model.TreeAssembly
import Research.Model.CategoryMemory
import Research.Model.ContinualReader
import Research.Model.ResponseMemory
import Research.Model.EventMemory
import Research.Model.RevisionMemory
import Research.Model.SupportMemory
import Research.Model.QuantityMemory
import Research.Model.Regionalization
import Research.Model.RegionalRecall
import Research.Model.FrozenPrograms
import Research.Model.FrozenLab
import Research.Model.FrozenCycles
import Research.Model.FrozenMotor
import Research.Model.FrozenCode
import Research.Model.FrozenGraph
import Research.Model.GuiNavigation
import Research.GuiHomeostasis
import Research.NERVALink
