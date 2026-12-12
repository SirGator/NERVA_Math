/-
# NERVA Research — Wurzelmodul

Der Forschungsbereich von NERVA (`NERVA_lean/research/`) ist ein eigenständiges
Lean-Modul. Dieses Wurzelmodul führt alle Forschungsteile zusammen, damit
`lake build Research` den gesamten Bereich übersetzt und prüft.

| Modul | Inhalt |
|---|---|
| `Research.Framework` | der mechanismus-unabhängige Rahmen (System, `run`, `Reachable`, `LocalRule`) |
| `Research.Goals` | die formalen Sollzustände G0–G7 und die Meilenstein-Prädikate |
| `Research.Dependencies` | bewiesene Abhängigkeiten zwischen den Sollzuständen |
| `Research.Necessary` | notwendige Bedingungen und Unmöglichkeitsaussagen |
| `Research.Counterexamples` | explizite Gegenbeispiele zu widerlegten Hypothesen |
| `Research.Model.TwoAssociation` | das Zwei-Assoziations-Modell und der erste Meilenstein |
| `Research.Model.GuiNavigation` | Tastenwahl, gepaarte Ziele und kalibrierte Navigation |
| `Research.Model.Grounding` | Reizkollisionen, notwendige Evidenz vor der Tastenwahl und offene Übertragung |
| `Research.Model.PairedMotor` | Frühe Kontextinformation, Treffergrenze und Abdeckung vertauschter Motorports |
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
import Research.Goals
import Research.Dependencies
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
import Research.Model.FrozenPrograms
import Research.Model.FrozenLab
import Research.Model.FrozenCycles
import Research.Model.FrozenMotor
import Research.Model.FrozenCode
import Research.Model.FrozenGraph
import Research.Model.GuiNavigation
import Research.GuiHomeostasis
import Research.NERVALink
