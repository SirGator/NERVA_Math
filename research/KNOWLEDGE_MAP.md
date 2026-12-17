# Die mathematische Wissenskarte von NERVA

> **Was wissen wir? Woher wissen wir es? Unter welchen Bedingungen gilt es?
> Was folgt daraus? Was fehlt dem System?**
>
> Diese Karte beantwortet diese fünf Fragen. Sie ist die menschlich lesbare
> Fassung von `research/knowledge/catalog.yaml`; beide Dateien werden von
> `research/validation/check_catalog.py` gegeneinander geprüft.

Die Karte ordnet das mathematische Wissen des Forschungsbereichs **nach Art und
Gültigkeit der Aussage**, nicht nach Datei. Sie ist damit die Antwort auf eine
Gefahr, die mit der Größe des Formalismus wächst: Aus hunderten bewiesenen
Sätzen lässt sich auf den ersten Blick nicht ablesen, was eine Grundregel ist,
was daraus folgt und was tatsächlich eine neue Erkenntnis über neuronale
Systeme darstellt.

---

## 1 Wozu diese Karte

Der Forschungsbereich formalisiert zwei Dinge gleichzeitig: die Regeln, die
NERVA heute implementiert, und die Fähigkeiten, die NERVA erreichen soll
(SPEC §6). Beides erzeugt Beweise. Beweise allein sind aber kein Erkenntnisstand.

Diese Karte trennt deshalb streng:

| Frage | Beantwortet durch |
|---|---|
| **Was wissen wir?** | §5 — alle 1813 katalogisierten Aussagen mit Geltungsbereich |
| **Woher wissen wir es?** | §5 (*Lean:*-Feld) — jeder Eintrag nennt den bewiesenen Satz |
| **Unter welchen Bedingungen gilt es?** | §5 (*Geltung:*- und *Annahmen:*-Feld) |
| **Was folgt daraus?** | §6 — die Abhängigkeitsketten von Definition zu Mechanismus |
| **Was fehlt dem System?** | §7 — die offenen Ziele, Mechanismen und Experimente |

Die Karte ersetzt den Code nicht. Sie macht ihn lesbar. Wer eine einzelne
mathematische Aussage im Detail nachvollziehen will, folgt dem *Lean:*-Verweis
in die Quelle.

### Abgrenzung zur Bibliotheksverifikation

Die Karte erfasst **nur** den Forschungsbereich unter `research/`. Die
Bibliotheksverifikation unter `NERVA/` untersucht die mathematischen
Eigenschaften der bereits implementierten Rust-Regeln und ist ein eigener
Bereich. Beide sind verbunden: die Ebene 4 enthält die Schnittstelle
(`Research.NERVALink`), die aussagt, wo die mathematische Modellierung und der
produktive Code auseinandergehen.

---

## 2 Die sechs Ebenen

Die sechs Ebenen ordnen das Wissen von unten nach oben. Jede Ebene beantwortet
eine eigene Frage und stützt sich auf die darunterliegende.

| # | Ebene | Frage | Lean | Einträge |
|---|---|---|---|---|
| 1 | **Mathematische Grundlagen** | Was ist ein System, ein Zustand, ein Übergang, eine lokale Regel? | `Research.Framework` | 9 |
| 2 | **Funktionale Sollzustände** | Was bedeutet Gedächtnis, Lernen, Vorhersage, Generalisierung? | `Research.Goals`, `Research.GoalsStrong`, `Research.Cognitive.*` | 37 |
| 3 | **Allgemeine Systemgesetze** | Welche Eigenschaften folgen unabhängig von einer konkreten Implementierung? | `Research.Necessary`, `Research.Dependencies`, `Research.Counterexamples`, `Research.Scaling.*`, `Research.Temporal.*`, `Research.Allometry.*`, `Research.AESM.*`, `Research.Selectivity.*`, `Research.Regulation.*`, `Research.Ladder.*`, `Research.LinkStudy.*`, `Research.LocalDynamics.*`, `Research.Integrated.*`, `Research.ActionChoice.*`, `Research.Conditioning.*`, `Research.Integration.*` | 683 |
| 4 | **Mathematische Systemmodelle** | Wie verhalten sich konkrete Kombinationen von Regeln? | `Research.Model.*`, `Research.Cognitive.*`, `Research.Integration.*`, `Research.Generalization.*`, `Research.Tissue.*`, `Research.Perception.*` | 1058 |
| 5 | **Forschungserkenntnisse** | Was ist möglich, was ist unmöglich, was ist notwendig? | — (dokumentarisch) | 11 |
| 6 | **Neue Mechanismen** | Was müssen wir entwickeln, damit das System seine Ziele erreicht? | — (dokumentarisch) | 15 |

**Summe: 1813 Einträge.**

Die Ebenen 5 und 6 haben bewusst kein eigenes Lean-Modul: sie sind Verdichtungen
der Ebenen 1–4 zu benannten, referenzierbaren Aussagen. Ebene 5 verdichtet zu
*Erkenntnissen* (`F-1` … `F-11`, siehe `research/findings/`), Ebene 6 zu
*Mechanismen* (`M-1` … `M-11`, siehe `research/mechanisms/`).

### Warum die Ebene 3 wichtig ist

Ebene 3 sammelt allgemeine Systemgesetze und bedingte Sätze für
ausdrücklich angegebene Modellklassen. Für jeden Eintrag sind die
jeweiligen Annahmen maßgeblich. Eine Aussage über einen isolierten
Kontakttausch setzt etwa unveränderte übrige Eingänge voraus.
Die Übertragung auf eine Implementierung erfordert den gesonderten
Nachweis dieser Voraussetzungen.

---

## 3 Beweise sind nicht Erkenntnisse

Die Zahlen des Forschungsbereichs dürfen nicht miteinander verwechselt werden:

```text
 2686  bewiesene Sätze in Bibliotheksverifikation und Forschungsbereich
      ├── 123  in der Bibliotheksverifikation (NERVA/)
      └── 2563  im Forschungsbereich (research/lean/)
              ├── 1805  in der Wissenskarte zitierte Lean-Sätze
              └── 758  Hilfssätze (LEM)
 1880  katalogisierte Einträge (DEF/ASM/LAW/NEC/SUF/IMP/HYP/MEC)
  11  Forschungserkenntnisse (F-1 … F-11)
  11  Mechanismen (M-1 … M-11)
```

Die 758 Hilfssätze werden nicht einzeln im Katalog geführt. Die Prüfung
`check_catalog.py` zählt Deklarationen mit `theorem` oder `lemma` in den
Lean-Quellen und gleicht sie mit dem Katalog ab.

### Verteilung der Hilfssätze je Modul

| Modul | Sätze | zitiert | Hilfssätze (LEM) |
|---|---|---|---|
| `Research.Framework` | 4 | 2 | 2 |
| `Research.Goals` | 1 | 1 | 0 |
| `Research.Necessary` | 11 | 11 | 0 |
| `Research.Dependencies` | 15 | 8 | 7 |
| `Research.Counterexamples` | 8 | 4 | 4 |
| `Research.Model.TwoAssociation` | 50 | 8 | 42 |
| `Research.Model.SoftLanding` | 25 | 4 | 21 |
| `Research.Model.Sequential` | 15 | 3 | 12 |
| `Research.Model.Horizon` | 22 | 3 | 19 |
| `Research.Model.Coupling` | 24 | 4 | 20 |
| `Research.Model.PoolProjection` | 6 | 3 | 3 |
| `Research.Model.Combined` | 5 | 3 | 2 |
| `Research.Model.RecruitedNetwork` | 12 | 6 | 6 |
| `Research.Model.RecruitedEvaluation` | 13 | 9 | 4 |
| `Research.Model.RecruitedProtection` | 5 | 5 | 0 |
| `Research.Model.RecruitedTiming` | 3 | 3 | 0 |
| `Research.Model.RecruitedRegulation` | 8 | 5 | 3 |
| `Research.Model.RecruitedDevelopment` | 7 | 5 | 2 |
| `Research.Model.RecruitedScaling` | 3 | 3 | 0 |
| `Research.Model.RecruitedInterleaving` | 6 | 5 | 1 |
| `Research.Model.RecruitedDevelopmentClock` | 5 | 5 | 0 |
| `Research.Model.RecruitedAfferentBudget` | 2 | 2 | 0 |
| `Research.Model.RecruitedPriority` | 4 | 4 | 0 |
| `Research.Model.RecruitedDevelopmentBatch` | 5 | 5 | 0 |
| `Research.Model.RecruitedConsolidation` | 5 | 5 | 0 |
| `Research.Model.RecruitedLateLearning` | 2 | 2 | 0 |
| `Research.Model.RecruitedForecast` | 3 | 3 | 0 |
| `Research.Model.RecruitedForecastAdaptation` | 5 | 5 | 0 |
| `Research.Model.RecruitedGeneralization` | 6 | 6 | 0 |
| `Research.Model.RecruitedRecombination` | 5 | 5 | 0 |
| `Research.Model.RecruitedContextPrediction` | 7 | 7 | 0 |
| `Research.Model.RecruitedForecastGrowth` | 5 | 5 | 0 |
| `Research.Model.RecruitedForecastReplacement` | 6 | 6 | 0 |
| `Research.Model.RecruitedUniqueCover` | 7 | 7 | 0 |
| `Research.Model.RecruitedContextualCover` | 6 | 6 | 0 |
| `Research.Model.RecruitedContinualCover` | 5 | 5 | 0 |
| `Research.Model.RecruitedSaturatedCover` | 6 | 6 | 0 |
| `Research.Model.RecruitedPoolScaling` | 6 | 6 | 0 |
| `Research.Model.RecruitedLearnedRelay` | 6 | 6 | 0 |
| `Research.Model.RecruitedExclusiveRelay` | 6 | 6 | 0 |
| `Research.Model.RecruitedRelayExchange` | 5 | 5 | 0 |
| `Research.Model.RecruitedRelayCycle` | 5 | 5 | 0 |
| `Research.Model.RecruitedRelayFeedback` | 5 | 5 | 0 |
| `Research.Model.RecruitedPrefixFeedback` | 5 | 5 | 0 |
| `Research.Model.RecruitedAmbiguousFeedback` | 5 | 5 | 0 |
| `Research.Model.RecruitedSharedSlotCycle` | 5 | 5 | 0 |
| `Research.Model.RecruitedRankedSlotCycle` | 5 | 5 | 0 |
| `Research.Model.PaddleBall` | 5 | 5 | 0 |
| `Research.Model.PaddlePlasticity` | 3 | 3 | 0 |
| `Research.Model.PaddleForecast` | 6 | 6 | 0 |
| `Research.Model.PaddleMotor` | 6 | 6 | 0 |
| `Research.Model.PaddleTracking` | 3 | 3 | 0 |
| `Research.Model.PaddleIntercept` | 4 | 4 | 0 |
| `Research.Model.PaddleRally` | 4 | 0 | 4 |
| `Research.GuiHomeostasis` | 2 | 0 | 2 |
| `Research.Model.Discovery` | 4 | 0 | 4 |
| `Research.Model.FiniteLoop` | 5 | 0 | 5 |
| `Research.Model.FrozenGraph` | 0 | 0 | 0 |
| `Research.Model.Grounding` | 12 | 7 | 5 |
| `Research.Model.PairedMotor` | 12 | 9 | 3 |
| `Research.Model.FastMemory` | 21 | 13 | 8 |
| `Research.Model.SequenceMemory` | 15 | 10 | 5 |
| `Research.Model.PassageMemory` | 14 | 7 | 7 |
| `Research.Model.PlasticMemory` | 10 | 7 | 3 |
| `Research.Model.DocumentMemory` | 16 | 10 | 6 |
| `Research.Model.ContextMemory` | 14 | 9 | 5 |
| `Research.Model.EditMemory` | 24 | 17 | 7 |
| `Research.Model.WorkingMemory` | 14 | 10 | 4 |
| `Research.Model.VisualReader` | 24 | 15 | 9 |
| `Research.Model.BindingReader` | 27 | 23 | 4 |
| `Research.Model.AnswerMemory` | 12 | 9 | 3 |
| `Research.Model.CapabilityLab` | 10 | 8 | 2 |
| `Research.Model.Corroboration` | 25 | 20 | 5 |
| `Research.Model.Allocation` | 20 | 20 | 0 |
| `Research.Model.Clarification` | 25 | 25 | 0 |
| `Research.Model.RoleMemory` | 25 | 25 | 0 |
| `Research.Model.RoleFeedback` | 25 | 25 | 0 |
| `Research.Model.PathUpdate` | 10 | 10 | 0 |
| `Research.Model.SegmentMemory` | 25 | 25 | 0 |
| `Research.Model.TreeAssembly` | 10 | 10 | 0 |
| `Research.Model.CategoryMemory` | 30 | 30 | 0 |
| `Research.Model.ResponseMemory` | 30 | 30 | 0 |
| `Research.Model.EventMemory` | 30 | 30 | 0 |
| `Research.Model.RevisionMemory` | 36 | 36 | 0 |
| `Research.Model.SupportMemory` | 33 | 32 | 1 |
| `Research.Cognitive.ContextContact` | 13 | 3 | 10 |
| `Research.Cognitive.ContextSupport` | 10 | 1 | 9 |
| `Research.Cognitive.RelativeBinding` | 6 | 4 | 2 |
| `Research.Cognitive.SpacingCollision` | 4 | 1 | 3 |
| `Research.Integration.LearnedBinding` | 2 | 1 | 1 |
| `Research.Integration.TemporalBinding` | 8 | 0 | 8 |
| `Research.Model.QuantityMemory` | 33 | 32 | 1 |
| `Research.Model.Regionalization` | 24 | 24 | 0 |
| `Research.Model.RegionalRecall` | 31 | 31 | 0 |
| `Research.Model.ContinualReader` | 30 | 30 | 0 |
| `Research.Model.Observation` | 9 | 0 | 9 |
| `Research.Model.FrozenPrograms` | 0 | 0 | 0 |
| `Research.Model.GuiNavigation` | 6 | 0 | 6 |
| `Research.Model.GuiRouting` | 7 | 0 | 7 |
| `Research.Model.GuiScaling` | 9 | 0 | 9 |
| `Research.NERVALink` | 8 | 3 | 5 |
| `Research.Cognitive.Abstraction` | 1 | 1 | 0 |
| `Research.Cognitive.Attention` | 1 | 1 | 0 |
| `Research.Cognitive.Causality` | 3 | 2 | 1 |
| `Research.Cognitive.Composition` | 0 | 0 | 0 |
| `Research.Cognitive.Curiosity` | 3 | 3 | 0 |
| `Research.Cognitive.GoalFormation` | 1 | 1 | 0 |
| `Research.Cognitive.Metacognition` | 2 | 2 | 0 |
| `Research.Cognitive.Metaplasticity` | 2 | 2 | 0 |
| `Research.Cognitive.Planning` | 1 | 1 | 0 |
| `Research.Cognitive.PlasticPair` | 3 | 3 | 0 |
| `Research.Cognitive.WorkingMemory` | 3 | 3 | 0 |
| `Research.GoalsStrong` | 5 | 4 | 1 |
| `Research.Integration.CognitiveDependencies` | 10 | 10 | 0 |
| `Research.Integration.Counterexamples` | 7 | 7 | 0 |
| `Research.Integration.JointReachability` | 4 | 2 | 2 |
| `Research.Integration.MechanismNecessity` | 2 | 2 | 0 |
| `Research.Integration.RuleInteraction` | 8 | 7 | 1 |
| `Research.Scaling.Capacity` | 2 | 2 | 0 |
| `Research.Scaling.CapacityAudit` | 13 | 11 | 2 |
| `Research.Scaling.Connectivity` | 3 | 1 | 2 |
| `Research.Scaling.DevelopmentTime` | 5 | 5 | 0 |
| `Research.Scaling.Expressivity` | 3 | 3 | 0 |
| `Research.Generalization.ActionMemory` | 3 | 2 | 1 |
| `Research.Generalization.CausalLearning` | 5 | 4 | 1 |
| `Research.Generalization.CompositionalLearning` | 4 | 3 | 1 |
| `Research.Generalization.EffectCompetition` | 5 | 3 | 2 |
| `Research.Generalization.EmergentHierarchy` | 4 | 3 | 1 |
| `Research.Generalization.ErrorCorrection` | 5 | 3 | 2 |
| `Research.Generalization.MemoryConsolidation` | 4 | 3 | 1 |
| `Research.Generalization.PerceptualInvariance` | 5 | 4 | 1 |
| `Research.Generalization.PredictiveDynamics` | 3 | 2 | 1 |
| `Research.Generalization.RepresentationFormation` | 5 | 4 | 1 |
| `Research.Generalization.SignalStability` | 5 | 4 | 1 |
| `Research.Generalization.Specialization` | 4 | 2 | 2 |
| `Research.Generalization.TemporalAbstraction` | 3 | 3 | 0 |
| `Research.Tissue.ActionRepair` | 5 | 1 | 4 |
| `Research.Tissue.Communication` | 3 | 1 | 2 |
| `Research.Tissue.Continual` | 3 | 1 | 2 |
| `Research.Tissue.Continuity` | 3 | 1 | 2 |
| `Research.Tissue.Feedback` | 4 | 1 | 3 |
| `Research.Tissue.Plasticity` | 5 | 1 | 4 |
| `Research.Tissue.Regions` | 4 | 1 | 3 |
| `Research.Tissue.Release` | 5 | 1 | 4 |
| `Research.Tissue.Stability` | 5 | 1 | 4 |
| `Research.Tissue.ViewLearning` | 11 | 1 | 10 |
| `Research.Tissue.DevelopmentField` | 11 | 7 | 4 |
| `Research.Tissue.EffectOnset` | 7 | 6 | 1 |
| `Research.Tissue.GrowthBudget` | 8 | 7 | 1 |
| `Research.Tissue.ReturnPath` | 6 | 5 | 1 |
| `Research.Perception.ContinualGeneralization` | 4 | 4 | 0 |
| `Research.Perception.DevelopmentalIntegration` | 3 | 3 | 0 |
| `Research.Perception.FunctionalSpecialization` | 3 | 2 | 1 |
| `Research.Perception.InformationPreservation` | 4 | 4 | 0 |
| `Research.Perception.MonocularParallax` | 10 | 4 | 6 |
| `Research.Perception.YawAmbiguity` | 4 | 2 | 2 |
| `Research.Perception.SymmetricParallax` | 14 | 6 | 8 |
| `Research.Perception.ArrivalBins` | 12 | 5 | 7 |
| `Research.Perception.RetinalOffset` | 12 | 5 | 7 |
| `Research.Perception.InhibitoryDynamics` | 4 | 3 | 1 |
| `Research.Perception.MemoryConsolidationDynamics` | 4 | 4 | 0 |
| `Research.Perception.ReceptiveFieldDevelopment` | 6 | 6 | 0 |
| `Research.Perception.LateralField` | 13 | 6 | 7 |
| `Research.Perception.LateralPools` | 12 | 7 | 5 |
| `Research.Perception.LateralRecall` | 15 | 7 | 8 |
| `Research.Perception.LateralReserve` | 12 | 7 | 5 |
| `Research.Perception.LateralSeparation` | 9 | 6 | 3 |
| `Research.Perception.RateAccess` | 17 | 13 | 4 |
| `Research.Perception.RateControl` | 12 | 8 | 4 |
| `Research.Perception.RateStability` | 8 | 5 | 3 |
| `Research.Perception.EnsembleCompetition` | 11 | 8 | 3 |
| `Research.Perception.ContextRouting` | 7 | 5 | 2 |
| `Research.Perception.PulseIntegration` | 7 | 0 | 7 |
| `Research.Perception.RelayAdaptation` | 18 | 8 | 10 |
| `Research.Perception.RelaySymmetry` | 12 | 6 | 6 |
| `Research.Perception.RelayTransfer` | 17 | 9 | 8 |
| `Research.Perception.SensoryAdaptation` | 20 | 10 | 10 |
| `Research.Perception.SensorimotorPrediction` | 4 | 3 | 1 |
| `Research.Perception.SpontaneousReactivation` | 3 | 2 | 1 |
| `Research.Perception.TemporalSelectivity` | 3 | 3 | 0 |
| `Research.Scaling.Activity` | 4 | 2 | 2 |
| `Research.Scaling.Consolidation` | 4 | 2 | 2 |
| `Research.Scaling.Counterexamples` | 4 | 2 | 2 |
| `Research.Scaling.Coverage` | 5 | 3 | 2 |
| `Research.Scaling.DiscreteCapacity` | 5 | 2 | 3 |
| `Research.Scaling.Feasibility` | 5 | 3 | 2 |
| `Research.Scaling.Feedback` | 4 | 2 | 2 |
| `Research.Scaling.Foundations` | 1 | 0 | 1 |
| `Research.Scaling.GraphCuts` | 3 | 2 | 1 |
| `Research.Scaling.Growth` | 7 | 3 | 4 |
| `Research.Scaling.Locality` | 3 | 2 | 1 |
| `Research.Scaling.Projection` | 6 | 3 | 3 |
| `Research.Scaling.ReceptorInformation` | 5 | 2 | 3 |
| `Research.Scaling.Redundancy` | 2 | 1 | 1 |
| `Research.Scaling.RegionalCoupling` | 6 | 3 | 3 |
| `Research.Scaling.RegionalMass` | 4 | 2 | 2 |
| `Research.Scaling.RobustCapacity` | 4 | 2 | 2 |
| `Research.Scaling.ScalingLaws` | 5 | 3 | 2 |
| `Research.Scaling.TemporalCapacity` | 4 | 4 | 0 |
| `Research.Allometry.Geometry` | 12 | 8 | 4 |
| `Research.Allometry.RegionalGrowth` | 5 | 5 | 0 |
| `Research.Allometry.Relations` | 7 | 6 | 1 |
| `Research.Allometry.Wiring` | 6 | 5 | 1 |
| `Research.Temporal.Access` | 5 | 4 | 1 |
| `Research.Temporal.Acquisition` | 6 | 5 | 1 |
| `Research.Temporal.Integration` | 7 | 7 | 0 |
| `Research.Temporal.Plasticity` | 6 | 5 | 1 |
| `Research.AESM.ConductionPlasticity` | 10 | 8 | 2 |
| `Research.AESM.ConductionSymmetry` | 6 | 0 | 6 |
| `Research.AESM.DynamicGeometry` | 4 | 3 | 1 |
| `Research.AESM.EnergeticStability` | 8 | 7 | 1 |
| `Research.AESM.GrowthEfficiency` | 6 | 5 | 1 |
| `Research.AESM.MemoryProtection` | 6 | 5 | 1 |
| `Research.AESM.PathSelfOrganization` | 12 | 12 | 0 |
| `Research.AESM.ResourceDynamics` | 13 | 10 | 3 |
| `Research.AESM.StructuralPlasticity` | 5 | 5 | 0 |
| `Research.AESM.WiringEconomy` | 6 | 5 | 1 |
| `Research.Selectivity.ContactExchange` | 12 | 11 | 1 |
| `Research.Selectivity.Interventions` | 10 | 9 | 1 |
| `Research.Selectivity.LocalCompetition` | 6 | 6 | 0 |
| `Research.Selectivity.ResponseHistory` | 11 | 9 | 2 |
| `Research.Selectivity.Transfer` | 5 | 3 | 2 |
| `Research.Selectivity.WeakInputs` | 6 | 5 | 1 |
| `Research.Regulation.Identity` | 6 | 6 | 0 |
| `Research.Regulation.Inhibition` | 5 | 5 | 0 |
| `Research.Regulation.LocalAccounts` | 5 | 5 | 0 |
| `Research.Regulation.MaskReadout` | 7 | 3 | 4 |
| `Research.Regulation.Maturation` | 5 | 5 | 0 |
| `Research.Regulation.PathEconomy` | 8 | 8 | 0 |
| `Research.Regulation.PatternSeparation` | 12 | 11 | 1 |
| `Research.Regulation.RelayFiltering` | 5 | 5 | 0 |
| `Research.Regulation.Sequence` | 6 | 6 | 0 |
| `Research.Regulation.Stationarity` | 8 | 8 | 0 |
| `Research.Regulation.Study` | 5 | 4 | 1 |
| `Research.Regulation.TemporalStability` | 6 | 6 | 0 |
| `Research.Ladder.Composition` | 4 | 4 | 0 |
| `Research.Ladder.Controls` | 8 | 8 | 0 |
| `Research.Ladder.Exclusivity` | 10 | 10 | 0 |
| `Research.Ladder.Masks` | 6 | 0 | 6 |
| `Research.Ladder.Retention` | 8 | 8 | 0 |
| `Research.Ladder.Timing` | 5 | 4 | 1 |
| `Research.LinkStudy.Coincidence` | 7 | 6 | 1 |
| `Research.LinkStudy.Composition` | 8 | 7 | 1 |
| `Research.LinkStudy.Counts` | 4 | 1 | 3 |
| `Research.LinkStudy.Degree` | 10 | 10 | 0 |
| `Research.LinkStudy.Density` | 8 | 8 | 0 |
| `Research.LinkStudy.Overlap` | 10 | 8 | 2 |
| `Research.LinkStudy.Readout` | 8 | 6 | 2 |
| `Research.LinkStudy.Sampling` | 5 | 4 | 1 |
| `Research.LinkStudy.Shared` | 10 | 6 | 4 |
| `Research.LinkStudy.Timing` | 9 | 5 | 4 |
| `Research.LinkStudy.Waves` | 5 | 4 | 1 |
| `Research.LocalDynamics.Association` | 12 | 9 | 3 |
| `Research.LocalDynamics.Budget` | 19 | 14 | 5 |
| `Research.LocalDynamics.Competition` | 8 | 8 | 0 |
| `Research.LocalDynamics.Dendrites` | 6 | 5 | 1 |
| `Research.LocalDynamics.Exploration` | 8 | 4 | 4 |
| `Research.LocalDynamics.Flow` | 11 | 10 | 1 |
| `Research.LocalDynamics.Habituation` | 8 | 6 | 2 |
| `Research.LocalDynamics.Homeostasis` | 11 | 10 | 1 |
| `Research.LocalDynamics.Motor` | 7 | 7 | 0 |
| `Research.LocalDynamics.Relay` | 6 | 6 | 0 |
| `Research.LocalDynamics.Replay` | 7 | 5 | 2 |
| `Research.Integrated.Continuity` | 7 | 7 | 0 |
| `Research.Integrated.Exploration` | 4 | 4 | 0 |
| `Research.Integrated.Joint` | 7 | 7 | 0 |
| `Research.ActionChoice.Comparison` | 8 | 3 | 5 |
| `Research.ActionChoice.Controls` | 9 | 5 | 4 |
| `Research.ActionChoice.Current` | 14 | 9 | 5 |
| `Research.ActionChoice.Dendrite` | 11 | 7 | 4 |
| `Research.ActionChoice.Gates` | 4 | 4 | 0 |
| `Research.ActionChoice.History` | 5 | 5 | 0 |
| `Research.ActionChoice.ActionCopy` | 11 | 4 | 7 |
| `Research.ActionChoice.MotorRace` | 3 | 2 | 1 |
| `Research.ActionChoice.MotorInput` | 7 | 0 | 7 |
| `Research.ActionChoice.PairedTiming` | 5 | 0 | 5 |
| `Research.ActionChoice.QuorumInterference` | 5 | 0 | 5 |
| `Research.ActionChoice.Exposure` | 2 | 0 | 2 |
| `Research.ActionChoice.ArrivalLearning` | 6 | 0 | 6 |
| `Research.ActionChoice.SensoryTimeout` | 5 | 0 | 5 |
| `Research.ActionChoice.CameraEndpoint` | 8 | 3 | 5 |
| `Research.ActionChoice.RecencyLatency` | 6 | 3 | 3 |
| `Research.ActionChoice.RecencySupport` | 7 | 4 | 3 |
| `Research.ActionChoice.EffectProtection` | 8 | 0 | 8 |
| `Research.ActionChoice.DirectedReturn` | 6 | 2 | 4 |
| `Research.ActionChoice.OpponentArbitration` | 7 | 3 | 4 |
| `Research.ActionChoice.Pilot` | 8 | 7 | 1 |
| `Research.ActionChoice.Relay` | 5 | 5 | 0 |
| `Research.ActionChoice.Scale` | 7 | 6 | 1 |
| `Research.ActionChoice.Slow` | 10 | 9 | 1 |
| `Research.ActionChoice.Triples` | 1 | 1 | 0 |
| `Research.Conditioning.Allocation` | 7 | 6 | 1 |
| `Research.Conditioning.Balance` | 7 | 5 | 2 |
| `Research.Conditioning.Branch` | 15 | 9 | 6 |
| `Research.Conditioning.Competition` | 9 | 5 | 4 |
| `Research.Conditioning.Context` | 13 | 7 | 6 |
| `Research.Conditioning.Evidence` | 7 | 6 | 1 |
| `Research.Conditioning.Explore` | 8 | 6 | 2 |
| `Research.Conditioning.Mixture` | 5 | 2 | 3 |
| `Research.Conditioning.Motor` | 10 | 6 | 4 |
| `Research.Conditioning.Offset` | 12 | 4 | 8 |
| `Research.Conditioning.Recurrence` | 10 | 9 | 1 |
| `Research.Conditioning.Regions` | 10 | 6 | 4 |
| `Research.Conditioning.Resources` | 7 | 5 | 2 |
| `Research.Conditioning.Timescales` | 14 | 8 | 6 |
| `Research.Conditioning.Tonic` | 8 | 5 | 3 |
| **Summe** | **2381** | **1738** | **643** |

---

## 4 Die neun Kategorien

Jede Aussage in dieser Karte trägt eine Kategorie. Die Kategorie beantwortet die
Frage, *was für eine Art von Aussage* das ist — nicht, in welcher Datei sie steht.

| Kürzel | Kategorie | Bedeutung | Prüffrage | Beispiel |
|---|---|---|---|---|
| **DEF** | Definition | Was *ist* etwas? | Gibt es eine formale Definition? | `KM-012` G2 — Gedächtnis |
| **ASM** | Annahme | Was wird vorausgesetzt? | Steht die Annahme in `research/assumptions/`? | `KM-146` A2 |
| **LAW** | Allgemeines Gesetz | Was gilt *immer*? | Gilt es ohne weitere Annahmen? | `KM-006` Erreichbarkeit ist lokal abgeschlossen |
| **NEC** | Notwendige Bedingung | Was muss gelten, damit ein Ziel erreichbar ist? | Ist das Gegenstück (SUF oder IMP) auch belegt? | `KM-035` G5 setzt G2 voraus |
| **SUF** | Hinreichende Bedingung | Was *genügt*, damit ein Ziel erreicht ist? | Ist die Bedingung selbst überprüfbar? | `KM-067` `rho·peak ≥ theta` |
| **IMP** | Unmöglichkeitsnachweis | Was kann *nicht* gelten? | Ist der Widerlegungsgegenstand präzise benannt? | `KM-078` TAM speichert A nicht dauerhaft |
| **HYP** | Offene Hypothese | Was vermutet, aber unbewiesen ist? | Ist die Widerlegungsschwelle angebbar? | `KM-131` Kanalzuordnung kann emergieren |
| **MEC** | Mechanismus | Welche konkrete lokale Regel erfüllt eine notwendige Bedingung? | Ist die notwendige Bedingung referenziert? | `KM-121` Spurenerhaltung |
| **LEM** | Hilfssatz | Welcher Zwischenschritt trägt eine Aussage? | Wird er je einzeln geführt? **Nein** — je Modul gezählt. | 643 Stück |

### Die Nichtentartung der Kategorien

Damit die Karte keine neuen trivialen Aussagen aufnimmt, gilt je Kategorie:

- **NEC** ohne **SUF** oder **IMP** ist unvollständig: eine notwendige
  Bedingung ohne Gegenstück ist keine Information.
- **SUF** muss die Bedingung *quantitativ* fassen. Ein „unter bestimmten
  Bedingungen gelingt es" ist keine hinreichende Bedingung.
- **IMP** muss den Widerlegungsgegenstand so genau fassen, dass der
  Unmöglichkeitssatz überprüfbar bleibt.
- **HYP** ist kein Beweis und wird nirgends als Beleg verwendet. Sie steht
  deshalb immer am Ende einer Kette, nie am Anfang.
- **DEF** und **ASM** dürfen nicht dasselbe sein: eine Annahme, die als
  Definition getarnt wird, würde das Ziel als Voraussetzung unterstellen —
  was SPEC §7 verbietet.

---

## 5 Die Einträge Ebene für Ebene

Die folgenden Abschnitte listen alle 1813 Einträge. Die Reihenfolge innerhalb einer
Ebene ist thematisch, nicht alphabetisch; die Ebene selbst ist die
Gliederung, weil sie den Erkenntnisstand von unten nach oben abbildet.

Jeder Eintrag nennt:

- **Lean:** den bewiesenen Satz (oder das Modul, in dem er steht),
- **Geltung:** für welche Systeme die Aussage gilt,
- **Annahmen:** die `A#` aus `research/assumptions/`, unter denen sie gilt,
- **Ziele:** die `G0` … `G7`, um die es geht,
- **Hängt ab von:** die `KM-###`, aus denen sie folgt,
- **Status:** *bewiesen*, *offen* oder *widerlegt*,
- **NERVA:** was sich in der praktischen Entwicklung ändert, wenn das gilt.

<!-- BEGIN: generierter Teil — nicht von Hand bearbeiten -->

### 5.1 Mathematische Grundlagen

*Was ist ein System, ein Zustand, ein Übergang, eine lokale Regel?*

**Lean-Module:** `Research.Framework`

**Quellen:** `research/lean/Research/Framework.lean`

**KM-001 · DEF · Der Systembegriff**

> Ein System ist eine Zustandsmenge, ein Anfangszustand, ein elementarer Schritt, eine Reizmessung, eine interne Repräsentation, ein Gedächtnis und eine Antwortfunktion.

*Lean:* `Research.System` · *Geltung:* Der Rahmen selbst; unabhängig von jeder Lernregel. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Signatur von `advance` hat bewusst keinen Platz für eine externe Bewertung. Damit sind R1-R4, R6 und R8 strukturell nicht darstellbar statt geprüft.

**KM-002 · DEF · Der elementare Schritt**

> `advance : State → Obs → State` ist der einzige Ort, an dem sich der Zustand ändert. Es gibt keine zweite, globale Zustandsänderung.

*Lean:* `Research.System.advance` · *Geltung:* Der Rahmen. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Verhindert, dass Außenstehendes (Belohnung, Label) in das System gelangt.

**KM-003 · DEF · Die Reizmessung**

> `reading : Obs → ℝ` gehört zur *Umwelt*, nicht zum System: der Reiz wird gemessen, nicht vom System erzeugt.

*Lean:* `Research.System.reading` · *Geltung:* Der Rahmen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Trennt Umgebungsrauschen systematisch von der internen Dynamik.

**KM-004 · DEF · Erreichbarkeit**

> `Reachable st` bedeutet: es gibt eine Reizfolge, die `st` erzeugt. Die Sollzustände quantifizieren über *alle* solchen Zustände.

*Lean:* `Research.System.Reachable` · *Geltung:* Der Rahmen; Definition von A3. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* — · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Verhindert, dass ein Sollzustand durch einen günstigen Moment erfüllt wird.

**KM-005 · DEF · Die lokale Regel**

> `LocalRule` bündelt, was eine lokale Lernregel strukturell ist: eine Funktion von präsynaptischer Aktivität, postsynaptischer Aktivität und eigenem Gewicht.

*Lean:* `Research.System.LocalRule` · *Geltung:* Der Rahmen. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Formale Fassung von R5/R6/R8.

**KM-006 · LAW · Erreichbarkeit ist lokal abgeschlossen**

> Ist `st` erreichbar, so ist auch `advance st o` erreichbar. Damit genügt es, Eigenschaften an lokalen Schritten zu zeigen, um sie über alle Reizfolgen auszuweisen.

*Lean:* `Research.System.reachable_advance` · *Geltung:* Jedes `Research.System`; ohne weitere Annahmen. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Die Brücke von der globalen zur lokalen Analyse — der Kern von SPEC §6.

**KM-007 · LAW · Der Anfangszustand und jede Reizfolge sind erreichbar**

> Der Anfangszustand und das Ergebnis jeder Reizfolge sind erreichbar.

*Lean:* `Research.System.reachable_initial` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Sichert, dass die Anfangslage nicht außerhalb der Betrachtung liegt.

**KM-140 · ASM · A3 — Erreichbarkeit umfasst alle Reizfolgen**

> `System.Reachable st` bedeutet: es gibt *irgendeine* Reizfolge, die `st` erzeugt. Die Sollzustände quantifizieren über alle solchen Zustände.

*Geltung:* Definitionsentscheidung; betrifft alle Sollzustände. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* — · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Verhindert, dass ein Ziel durch einen günstigen Moment erfüllt wird.

**KM-141 · ASM · A8 — Keine externe Bewertung im Lernpfad**

> `advance : State → Obs → State` hat keinen Platz für Fehlersignal, Belohnung oder Label; die Abwesenheit ist *strukturell*.

*Geltung:* Der Rahmen; fundamental. · *Annahmen:* A8 keine externe Bewertung · *Ziele:* — · *Hängt ab von:* KM-002 · *Status:* bewiesen

*NERVA:* R1-R4, R6, R8 in der Bibliotheksverifikation nachgewiesen.

### 5.2 Funktionale Sollzustände

*Was bedeutet Gedächtnis, Lernen, Vorhersage, Generalisierung?*

**Lean-Module:** `Research.Goals`, `Research.GoalsStrong`, `Research.Cognitive.*`, `Research.Integration.JointReachability`

**Quellen:** `research/lean/Research/Goals.lean`, `research/lean/Research/GoalsStrong.lean`, `research/lean/Research/Cognitive/`

**KM-010 · DEF · G0 — Stabilität**

> Ausgaben, Antworten und Gedächtniswerte bleiben in allen erreichbaren Zuständen betragsmäßig beschränkt.

*Lean:* `Research.G0` · *Geltung:* Jedes `Research.System`; die Schranke `B` ist ein Parameter. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Beschränktheit erlaubt auch ein vollständig inaktives System.

**KM-011 · DEF · G1 — Repräsentation**

> Es gibt zwei Reize, die das System intern unterscheidet: ihre Repräsentationen liegen um mindestens `gap` auseinander.

*Lean:* `Research.G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Die geprüften Implikationen sind in KM-598 festgehalten.

**KM-012 · DEF · G2 — Gedächtnis**

> Der Gedächtnisinhalt des Kanals `k` ändert sich erfahrungsabhängig um mindestens `d`. Dieser Betragsabstand überdauert jede Fortsetzung (`persists`).

*Lean:* `Research.G2` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Ohne `persists` wäre bereits jede Zustandsänderung ein 'Gedächtnis'.

**KM-013 · DEF · G3 — Assoziation**

> Nach zwei verschiedenen Erfahrungen unterscheiden sich jeweils die Antworten auf zwei Proben. Zwei verschiedene Kanäle weichen jeweils nach der zugehörigen Erfahrung vom Anfangswert ab.

*Lean:* `Research.G3` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Kern der Assoziationsfähigkeit von NERVA.

**KM-014 · DEF · G4 — Vorhersage**

> Die Antwort des Systems auf den *nächsten* Reiz weicht höchstens um `err` von der tatsächlichen Fortsetzung ab.

*Lean:* `Research.G4` · *Geltung:* Eine nichtleere Folge, vorgegebene Fehlergrenze und positive Trennmarge. · *Annahmen:* A4 endliche Meßbarkeit · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Die nötige Grundlage für antizipierendes Verhalten.

**KM-015 · DEF · G5 — Kontinuierliches Lernen**

> Zwei verschiedene Kanäle sind nach beiden Erfahrungen verändert. Der erste behält bei allen Fortsetzungen einen Mindestabstand zum Startwert.

*Lean:* `Research.G5` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Das Ziel, an dem NERVA in der Praxis gemessen wird.

**KM-016 · DEF · G6 — Generalisierung**

> Ein unbekannter Reiz wird strukturell näher an einem bekannten als an einem anderen repräsentiert.

*Lean:* `Research.G6` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G6 Generalisierung · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Der Schritt von Merken zu Verstehen.

**KM-017 · DEF · G7 — Rekombination**

> Die Antwort auf eine Kombination zweier bekannter Reizumgebungen setzt sich aus den Einzelantworten zusammen.

*Lean:* `Research.G7` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Der Weg von erlernten Bestandteilen zu neuer Ganzheit.

**KM-018 · DEF · Lokalität (Meilensteinform)**

> Es gibt *eine* Regel `f` für alle Kanäle: die Änderung des Gedächtniskanals `k` ist `f (präsynaptisch, postsynaptisch, eigenes Gewicht)`.

*Lean:* `Research.Locality` · *Geltung:* Jedes `Research.System` mit gewählten `pre`, `post`, `f`. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-002 · *Status:* bewiesen

*NERVA:* Die mathematische Fassung von R5: keine aufgabenspezifischen Verbindungen.

**KM-019 · DEF · Skalenrelative Nichtentartung**

> Der Erwerb erreicht mindestens den Anteil `ε` einer Referenzskala `scale`: `gap ≥ ε · scale` mit `ε > 0`.

*Lean:* `Research.ScaleRelative` · *Geltung:* Die Meilensteinformulierung; unabhängig vom Modell. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schließt aus, dass eine beliebig kleine Verbesserung als Erfolg zählt.

**KM-020 · DEF · Gemeinsamer Erwerb und gemeinsamer Abruf**

> Beide Assoziationen werden *nacheinander in derselben Lernhistorie* erworben und anschließend gemeinsam abgerufen.

*Lean:* `Research.JointAcquisition` · *Geltung:* Die Meilensteinformulierung. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Verschärfung, die der erste Meilenstein über die Definition von `Acquisition` vermissen ließ.

**KM-021 · DEF · Trennschärfe des Abrufs**

> Der Abruf des einen Inhalts wird durch den Abruf des anderen nicht verfälscht: jeder Inhalt ist exakt der Inhalt seines Kanals.

*Lean:* `Research.RetrievalSeparable` · *Geltung:* Die Meilensteinformulierung. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Trennt 'die Inhalte sind da' von 'die Inhalte sind unterscheidbar'.

**KM-022 · DEF · Kanalunabhängigkeit**

> Zwei Zustände, die sich nur im Gedächtnisinhalt von `k₂` unterscheiden, tragen nach einem Schritt denselben Inhalt von `k₁`.

*Lean:* `Research.ChannelIndependence` · *Geltung:* Jedes `Research.System`; **nicht** aus `Locality` ableitbar. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-018 · *Status:* bewiesen

*NERVA:* Die stärkere Forderung, die G3 und G5 tatsächlich brauchen (KM-082).

**KM-023 · DEF · Die Meilenstein-Prädikate**

> `Acquisition`, `Retention`, `Selectivity`, `Stability`, `Locality` fassen den ersten Meilenstein von SPEC §8 zusammen.

*Lean:* `Research.Acquisition` · *Geltung:* Die Meilensteinformulierung. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-018 · *Status:* bewiesen

*NERVA:* Der Auftrag, an dem die Übertragbarkeit auf NERVA gemessen wird.

**KM-024 · LAW · G0 gilt lokal**

> Ist das System global stabil, so bleibt jeder einzelne lokale Schritt im stabilen Bereich.

*Lean:* `Research.G0.local_step` · *Geltung:* Jedes `Research.System` mit `G0 s B`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-006, KM-010 · *Status:* bewiesen

*NERVA:* Macht Stabilität an lokalen Regeln prüfbar (F-6).

**KM-142 · ASM · A4 — Endliche Meßbarkeit der Reize**

> Jeder Reiz hat einen endlichen Messwert `reading : Obs → ℝ`.

*Geltung:* Betrifft alle quantitativen Aussagen, insbesondere G4. · *Annahmen:* A4 endliche Meßbarkeit · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-003 · *Status:* bewiesen

*NERVA:* Die Endlichkeit ist gegeben; die *Beschränktheit* ist eine Annahme über die Umwelt.

**KM-143 · ASM · A6 — Lokalität**

> Es gibt *eine* Regel für alle Kanäle; der Lernpfad sieht keine globalen Größen, Labels oder Bewertungen.

*Geltung:* Betrifft G3, G5 und den Meilenstein. · *Annahmen:* A6 Lokalität · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-018 · *Status:* bewiesen

*NERVA:* Formal überprüft für die isolierten Regeln; für die Kombination noch offen.

**KM-144 · ASM · A5 — Getrennte Kanäle**

> Eine Assoziation benötigt einen eigenen Kanal; zwei Kanäle unterscheiden sich (`k₁ ≠ k₂`) und der Lerndruck eines Kanals wird nicht von einem *fremden Reiz* ausgelöst.

*Geltung:* Betrifft G3, G5 und G7. · *Annahmen:* A5 getrennte Kanäle · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-052 · *Status:* bewiesen

*NERVA:* **Wichtig:** A5 trägt die *Unabhängigkeit der Lernprozesse* nicht (KM-082). Die inhaltliche Forderung ist `ChannelIndependence`.

**KM-527 · DEF · G8 · Selektives Arbeitsgedächtnis**

> Schreiben, Leeren, Halten und Abruf an k unabhängig beschreibbaren Plätzen.

*Lean:* `Research.G8` · *Geltung:* k ≥ 1, feste Kanäle und Reizarten, leerer Start, Codes −1, 0 und +1. · *Annahmen:* — · *Ziele:* G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Prüft die Kontrolle des Abrufs und die Unversehrtheit der anderen Plätze.

**KM-528 · DEF · G9 · Lernstabilität bei korrigierbarem Wissen**

> Ein alter Eintrag bleibt erhalten, ein zweiter ist nach jeder Protokollgeschichte in beide Richtungen revidierbar.

*Lean:* `Research.G9` · *Geltung:* Zwei Kanäle, positive Marge, je n gleichgerichtete Reize und beliebige Haltezeit. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Die Korrekturrichtung wird an der Wirkung der Evidenz geprüft.

**KM-529 · DEF · G10 · Hierarchische Repräsentationen**

> Ein Grobcode trennt zwei Klassen invariant, ein Feincode trennt ihre Varianten.

*Lean:* `Research.G10` · *Geltung:* Zwei binäre Merkmale, getrennte Abfragen, positiver Mindestabstand. · *Annahmen:* — · *Ziele:* G10 Hierarchische Repräsentationen · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Vermeidet den Verlust aller Details bei der Klassenbildung.

**KM-530 · DEF · G11 · Abstraktion und Konzeptbildung**

> Die zuerst fehlende Hierarchie entsteht nach Training und erhält beide Merkmale auch an der ausgelassenen Kombination.

*Lean:* `Research.G11` · *Geltung:* Drei Ecken des Quadrats im Training, vierte Ecke in beiden Abfragen ungesehen. · *Annahmen:* — · *Ziele:* G11 Abstraktion und Konzeptbildung · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Verbindet Erwerb, Übertragung und Erhalt.

**KM-531 · DEF · G12 · Kausaler Wissenserwerb**

> Eine feste Eingriffsfolge trennt direkte Wirkung und gemeinsame Ursache für beide verborgenen Ausgangswerte.

*Lean:* `Research.G12` · *Geltung:* Binäres Modell mit konstantem C je Versuch und positiver Entscheidungsmarge. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Isoliert den Informationsgewinn einer Intervention.

**KM-532 · DEF · G13 · Selektive Aufmerksamkeit**

> Der Kontext wählt eine von zwei Komponenten unabhängig vom jeweiligen Ablenker.

*Lean:* `Research.G13` · *Geltung:* Alle vier Eingabepaare und beide Kontextreize am selben Ausgangszustand. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Prüft einen wirksamen Wechsel des Lesers.

**KM-533 · DEF · G14 · Intrinsische Exploration**

> Ein lokal lernbarer Bereich erhält Vorrang vor Bekanntem und konstant hoher Abweichung. Nach Beherrschung sinkt sein Antrieb.

*Lean:* `Research.G14` · *Geltung:* Vergleich lokaler Fensterwerte für drei Quellen nach beliebiger Vorgeschichte. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Die Rangfolge ist ein Test für internen Antrieb, die Motorentscheidung bleibt offen.

**KM-534 · DEF · G15 · Zielbildung**

> Nach zwei unterschiedlichen Erfahrungen entstehen aus Gleichstand gegensätzliche stabile Präferenzen.

*Lean:* `Research.G15` · *Geltung:* Beide Optionen fehlen in den Episoden, beliebig viele neutrale Warteschritte. · *Annahmen:* — · *Ziele:* G15 Zielbildung · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Prüft einen intern ablesbaren Zielunterschied.

**KM-535 · DEF · G16 · Mehrstufige Handlungsplanung**

> Zwei Aktionen sind vorab ablesbar und werden in der geforderten Reihenfolge ausgeführt.

*Lean:* `Research.G16` · *Geltung:* Zwei gegensätzliche Routen mit gleichen Auslösern und beliebiger Wartezeit. · *Annahmen:* — · *Ziele:* G16 Mehrstufige Handlungsplanung · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Prüft die minimale zeitliche Bindung eines Plans.

**KM-536 · DEF · G17 · Logische Rekombination**

> Zwei erworbene Beiträge werden bei allen vier ungesehenen Abfragen gemäß XOR kombiniert.

*Lean:* `Research.G17` · *Geltung:* Positive Marge um null, beide Teile im Training, mindestens eine Antwort anfangs null. · *Annahmen:* — · *Ziele:* G17 Logische Rekombination · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Trennt exakte Addition von einer nichtadditiven Verknüpfung.

**KM-537 · DEF · G18 · Selbstständige Fehlerkorrektur**

> Nach Beobachtung einer Wirkung liegt der Fehler innerhalb der Toleranz. Eine richtige Prognose bleibt richtig.

*Lean:* `Research.G18` · *Geltung:* Zwei verschiedene Reize und eine positive Lücke zur Fehlerschwelle. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Prüft die Selektivität der Korrektur.

**KM-538 · DEF · G19 · Erkennen eigener Wissenslücken**

> Eine interne Rückfrage trennt zutreffende und klar fehlerhafte Prognosen.

*Lean:* `Research.G19` · *Geltung:* Beide Fälle im selben Zustand, Bereich und Fehlergrenzen vorgegeben. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Prüft kalibrierte Unsicherheit vor der nächsten Beobachtung.

**KM-539 · DEF · G20 · Funktionale Selbstorganisation**

> Aus Gleichstand entsteht für jede Präsentationsreihenfolge eine stabile eindeutige Zuordnung zu verschiedenen Ausgängen.

*Lean:* `Research.G20` · *Geltung:* Mindestens zwei Eingänge und Ausgänge, beliebige Wiederholungen der Trainingsreize. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Der Test legt die siegreiche Permutation nicht fest.

**KM-540 · DEF · Durchgehende Repräsentation**

> Dasselbe Reizpaar erreicht in jedem erreichbaren Zustand dieselbe positive Mindestdistanz.

*Lean:* `Research.G1strong` · *Geltung:* Einschließlich des Anfangszustands. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-011 · *Status:* bewiesen

*NERVA:* Erfasst auch die Startbedingung.

**KM-541 · DEF · Repräsentation nach Einübung**

> Die positive Distanz besteht nach einem festen Präfix bei jeder Fortsetzung.

*Lean:* `Research.G1after` · *Geltung:* Festes Reizpaar und feste Marge. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-011 · *Status:* bewiesen

*NERVA:* Erlaubt späten Erwerb.

**KM-542 · DEF · Beständige Übertragung**

> Am Trainingsende und danach liegt der ausgelassene Reiz mit Marge näher am passenden Beispiel.

*Lean:* `Research.G6stable` · *Geltung:* Ein gemeinsamer Prüfzustand für alle Abstände. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-016 · *Status:* bewiesen

*NERVA:* Schließt getrennte Glückstreffer aus.

**KM-548 · DEF · Gemeinsamer Prüfzustand**

> Eine Reizfolge erfüllt alle vorab festgelegten Zustandstests zugleich.

*Lean:* `Research.JointReachable` · *Geltung:* Ein System, eine Geschichte. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-004, KM-020 · *Status:* bewiesen

*NERVA:* Verhindert einen Netzwechsel zwischen Zielen.

**KM-549 · DEF · Gemeinsame Persistenz**

> Alle Ziele bestehen nach jedem weiteren endlichen Präfix.

*Lean:* `Research.JointPersistent` · *Geltung:* Beliebige Reizfortsetzungen. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-548 · *Status:* bewiesen

*NERVA:* Schließt unbemerkte zwischenzeitliche Ausfälle aus.

**KM-550 · DEF · Gemeinsamer Neuerwerb**

> Eine nichtleere Familie zunächst fehlender Fähigkeiten wird gemeinsam dauerhaft erreicht.

*Lean:* `Research.JointLearning` · *Geltung:* Die Testfamilie steht vorab fest. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-549 · *Status:* bewiesen

*NERVA:* Trennt erworbene Fähigkeiten von eingebauten Eigenschaften.

### 5.3 Allgemeine Systemgesetze

*Welche Eigenschaften folgen unabhängig von einer konkreten Implementierung?*

**Lean-Module:** `Research.Necessary`, `Research.Dependencies`, `Research.Counterexamples`, `Research.Scaling.*`, `Research.Temporal.*`, `Research.Allometry.*`, `Research.AESM.*`, `Research.Selectivity.*`, `Research.Regulation.*`, `Research.Ladder.*`, `Research.LinkStudy.*`, `Research.LocalDynamics.*`, `Research.Integrated.*`, `Research.ActionChoice.*`, `Research.Conditioning.*`, `Research.Integration.CognitiveDependencies`, `Research.Integration.MechanismNecessity`

**Quellen:** `research/lean/Research/Necessary.lean`, `research/lean/Research/Dependencies.lean`, `research/lean/Research/Counterexamples.lean`

**KM-030 · NEC · G0 begrenzt den Abstand von G1**

> Ist das System stabil mit Schranke `B` und repräsentiert es zwei Reize mit Abstand `gap`, so gilt `gap ≤ B`.

*Lean:* `Research.G0_G1_gap_le` · *Geltung:* Jedes `Research.System`; ohne Annahmen über den Lernmechanismus. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-010, KM-011 · *Status:* bewiesen

*NERVA:* Stabilität und Repräsentation sind nicht unabhängig wählbar.

**KM-031 · NEC · G0 begrenzt die Gedächtnisstärke**

> Aus `G0 s B` und `G2 s d` folgt `d ≤ B`.

*Lean:* `Research.G0_G2_gap_le` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-010, KM-012 · *Status:* bewiesen

*NERVA:* Ein zu enges Stabilitätsband erlaubt kein Gedächtnis.

**KM-032 · NEC · G0 begrenzt den Lernfortschritt**

> Aus `G0 s B` und `G5 s gap` folgt `gap ≤ B`.

*Lean:* `Research.G0_G5_gap_le` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* KM-010, KM-015 · *Status:* bewiesen

*NERVA:* Lernen und Stabilität teilen sich dieselbe Schranke.

**KM-033 · NEC · Gedächtnis erfordert eine erreichbare Zustandsänderung**

> Ist `G2 s d` erfüllt, so gibt es einen erreichbaren Zustand, dessen Gedächtnisinhalt sich vom Anfangszustand unterscheidet.

*Lean:* `Research.G2_requires_reachable_change` · *Geltung:* Jedes `Research.System`; benötigt die Definition von A3. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-004, KM-012 · *Status:* bewiesen

*NERVA:* Die `persists`-Klausel ist nicht Kosmetik (X-2).

**KM-034 · NEC · G4 legt eine Randbedingung an die Umwelt fest**

> Aus `G0 s B` und `G4 s err gap` folgt: die Reizmessungen der Umgebung müssen beschäftigt sein, mit `|reading next| ≤ B + err`.

*Lean:* `Research.G4_reading_bound` · *Geltung:* Jedes `Research.System`; setzt endliche Meßbarkeit voraus. · *Annahmen:* A4 endliche Meßbarkeit · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* KM-010, KM-014 · *Status:* bewiesen

*NERVA:* Vorhersage ist ohne *boundedness* der Umwelt nicht formulierbar.

**KM-035 · NEC · Kontinuierliches Lernen setzt Gedächtnis voraus**

> Aus `G5 s gap` folgt `G2 s gap`.

*Lean:* `Research.G5_implies_G2` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-012, KM-015 · *Status:* bewiesen

*NERVA:* Ohne bestehendes Gedächtnis gibt es nichts zu erweitern.

**KM-036 · NEC · Kontinuierliches Lernen setzt Repräsentation voraus**

> Aus `G5 s gap` folgt `G1 s gap`.

*Lean:* `Research.G5_implies_G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-011, KM-015 · *Status:* bewiesen

*NERVA:* Lernen setzt voraus, dass das Gelernte unterscheidbar ist.

**KM-037 · NEC · Assoziation setzt Repräsentation voraus**

> Aus `G3 s gap` folgt `G1 s gap`.

*Lean:* `Research.G3_implies_G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-011, KM-013 · *Status:* bewiesen

*NERVA:* Verknüpfung setzt unterscheidbare Bausteine voraus.

**KM-038 · NEC · Assoziation setzt eine messbare Änderung voraus**

> G3 liefert einen nach einer Erfahrung um mindestens gap veränderten Kanal. Die Dauerhaftigkeit aus G2 folgt daraus nicht.

*Lean:* `Research.G3_implies_G2_exists` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* KM-012, KM-013 · *Status:* bewiesen

*NERVA:* Ein Leerschritt kann die Änderung wieder löschen.

**KM-039 · NEC · Vorhersage setzt Repräsentation voraus**

> Aus `G4 s err gap` folgt `G1 s gap`.

*Lean:* `Research.G4_implies_G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-011, KM-014 · *Status:* bewiesen

*NERVA:* Vorhersagen setzt voraus, dass der nächste Reiz intern unterscheidbar ist.

**KM-040 · NEC · Generalisierung setzt Repräsentation voraus**

> Aus `G6 s gap` folgt `G1 s gap`.

*Lean:* `Research.G6_implies_G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-011, KM-016 · *Status:* bewiesen

*NERVA:* Ohne internen Merkmalsraum gibt es keine Ähnlichkeit.

**KM-041 · NEC · Rekombination setzt Repräsentation voraus**

> Aus `G7 s err gap` folgt `G1 s gap`.

*Lean:* `Research.G7_implies_G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* KM-011, KM-017 · *Status:* bewiesen

*NERVA:* Superposition setzt unterscheidbare Bestandteile voraus.

**KM-042 · LAW · Stabilität impliziert eine lokale Gewichtsschranke**

> Ist das System stabil, so ändert sich der Gedächtnisinhalt eines erreichbaren Kanals pro Schritt um höchstens `2B`.

*Lean:* `Research.G0_local_update_bound` · *Geltung:* Jedes `Research.System` mit `G0 s B`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-006, KM-010 · *Status:* bewiesen

*NERVA:* Stabilität ist global, aber lokal prüfbar — der Schritt zur Übertragbarkeit.

**KM-043 · LAW · Stabilität impliziert eine lokale Ausgabeschranke**

> Ist das System stabil, so bleibt die Ausgabe jedes erreichbaren Zustands bei `B`.

*Lean:* `Research.G0_local_readout_bound` · *Geltung:* Jedes `Research.System` mit `G0 s B`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-006, KM-010 · *Status:* bewiesen

*NERVA:* Die Ausgabeseite derselben Brücke.

**KM-044 · LAW · Lokalität schließt direkte Kanalkreuzrede aus**

> Sind präsynaptische Aktivität, postsynaptische Aktivität und eigenes Gewicht gleich, so ist die Aktualisierung des Kanals gleich. Eine Regel, die `k₂` *als Argument* sieht, erfüllt `Locality` nicht.

*Lean:* `Research.Locality_no_cross_talk` · *Geltung:* Jedes `Research.System` mit `Locality`. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-018 · *Status:* bewiesen

*NERVA:* Macht 'der Mechanismus ist lokal' zu einer prüfbaren Eigenschaft. **Achtung:** die Aussage gilt nur für *direkte* Kreuzrede (F-8, F-11).

**KM-045 · LAW · Lokalität bestimmt die Aktualisierung vollständig**

> Die Änderung eines Kanals ist eine Funktion der drei lokalen Größen — und nichts sonst.

*Lean:* `Research.Locality_update_determined` · *Geltung:* Jedes `Research.System` mit `Locality`. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-018 · *Status:* bewiesen

*NERVA:* Die zweite Hälfte der Folgesätze aus `Locality`.

**KM-046 · LAW · Die Abhängigkeiten zwischen den Zielen sind azyklisch**

> Die vierzehn eingetragenen Kanten zwischen den Zielen G0–G20 bilden einen azyklischen Graphen.

*Lean:* `Research.dependencyEdges_acyclic` · *Geltung:* Die in dependencyEdges gespeicherten Paare. Die semantische Prüfung steht in KM-598. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G3 Assoziation, G4 Vorhersage, G5 kontinuierliches Lernen, G6 Generalisierung, G7 Rekombination, G10 Hierarchische Repräsentationen, G11 Abstraktion und Konzeptbildung, G13 Selektive Aufmerksamkeit, G15 Zielbildung, G16 Mehrstufige Handlungsplanung, G19 Erkennen eigener Wissenslücken, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-035, KM-036, KM-037, KM-039, KM-040, KM-041 · *Status:* bewiesen

*NERVA:* Erlaubt, die Ziele in einer Reihenfolge zu bearbeiten statt zyklisch.

**KM-047 · IMP · Eine konstante Antwort repräsentiert nichts**

> Ein System mit konstanter Antwort erfüllt G1 nicht, unabhängig vom gewählten Abstand.

*Lean:* `Research.constant_response_no_G1` · *Geltung:* Jedes `Research.System` mit konstanter Antwortfunktion. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-011 · *Status:* bewiesen

*NERVA:* Die Randbedingung, an der sich 'es hat gelernt' messen lässt.

**KM-048 · IMP · Ein eingefrorenes Gedächtnis ist kein Gedächtnis**

> Ein System, dessen Gedächtnis sich nie ändert, erfüllt G2 nicht.

*Lean:* `Research.frozen_memory_no_G2` · *Geltung:* Jedes `Research.System` mit konstantem Gedächtnis. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-012 · *Status:* bewiesen

*NERVA:* Trennt 'das System hat Speicher' von 'das System nutzt ihn'.

**KM-049 · IMP · Das unbewegliche System erfüllt weder G1 noch G2**

> Ein System mit einem einzigen Zustand ist stabil, erfüllt aber weder G1 noch G2.

*Lean:* `Research.rigid_not_G1` · *Geltung:* Das konkrete System `rigidSystem`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* KM-047, KM-048 · *Status:* bewiesen

*NERVA:* Zeigt: die Rahmenbedingungen allein sind kein Funktionalitätsnachweis (X-1).

**KM-050 · IMP · Das brüchige System erfüllt G2 nicht**

> Ein System, dessen Repräsentation mit jedem Reiz alterniert, erfüllt G2 nicht: es ändert sich, aber die Änderung überdauert keine Fortsetzung.

*Lean:* `Research.brittle_not_G2` · *Geltung:* Das konkrete System `brittleSystem`. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-012 · *Status:* bewiesen

*NERVA:* Begründet die `persists`-Klausel in G2 (X-2).

**KM-051 · IMP · Das wachsende System erfüllt G0 nicht**

> Ein System, dessen Zustand mit jedem Reiz wächst, besitzt keine Schranke `B`.

*Lean:* `Research.growing_not_G0` · *Geltung:* Das konkrete System `growingSystem`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-010 · *Status:* bewiesen

*NERVA:* Die mathematische Begründung dafür, dass NERVA Schranken braucht (X-3).

**KM-052 · IMP · Gleichförmige Aktualisierung kann nicht assoziieren**

> Wenn alle Gedächtniskanäle denselben Wert tragen, ist die naive Selektivitätsbedingung erfüllt, ohne dass zwei Erfahrungen existieren.

*Lean:* `Research.uniform_update_no_selectivity` · *Geltung:* Jedes `Research.System` mit gleichförmiger Kanalaktualisierung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-013 · *Status:* bewiesen

*NERVA:* Begründet die verschärfte Formulierung von `Selectivity` (X-4, F-5).

**KM-543 · LAW · Starkes G1 impliziert G1**

> Durchgehende Trennung liefert einen erreichbaren Trennzeugen.

*Lean:* `Research.G1strong.implies_G1` · *Geltung:* Beliebiges System. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-540, KM-541 · *Status:* bewiesen

*NERVA:* Bestehende G1-Folgerungen bleiben nutzbar.

**KM-544 · LAW · Abstand unter Messfehler**

> Die gemessene Trennung beträgt mindestens die wahre Untergrenze minus 2ε.

*Lean:* `Research.separation_under_error` · *Geltung:* Zwei reelle Werte, Einzelfehler höchstens ε. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-540 · *Status:* bewiesen

*NERVA:* Eine Marge über 2ε garantiert einen positiven Restabstand.

**KM-545 · LAW · Übertragung erzwingt Trennung**

> Beständige Übertragung liefert G6 und eine nach dem Training erhaltene Trennung.

*Lean:* `Research.G6stable.transfer` · *Geltung:* Gleiche Marge, Dreiecksungleichung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-541, KM-542 · *Status:* bewiesen

*NERVA:* Das Reizpaar bleibt auch bei neuen Eingaben trennbar.

**KM-551 · LAW · Exakte Zerlegung des Wiedererwerbs**

> Gemeinsamer dauerhafter Erwerb nach jeder Vorgeschichte ist äquivalent zu einzelnem dauerhaftem Erwerb nach jeder Vorgeschichte.

*Lean:* `Research.recoverable_iff_each` · *Geltung:* Endliche Zielmenge, ein System, alle Fortsetzungen. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-549 · *Status:* bewiesen

*NERVA:* Erlaubt modulare Nachweise trotz gemeinsamem Zustand.

**KM-552 · SUF · Lokales Kriterium für gemeinsamen Erhalt**

> Nachlernbarkeit jedes fehlenden Ziels und Erhaltung bei jedem Einzelschritt reichen aus.

*Lean:* `Research.joint_of_progress` · *Geltung:* Endlich viele Ziele, alle erreichbaren Zustände. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-551 · *Status:* bewiesen

*NERVA:* Ersetzt die Suche nach einer einzigen vorgegebenen Reihenfolge.

**KM-554 · NEC · Korrektur verlangt Absenkung**

> Im veränderlichen Kanal existiert ein erreichbarer Schritt mit echter Abnahme.

*Lean:* `Research.G9.requires_decrease` · *Geltung:* G9 mit positiver Marge. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-528 · *Status:* bewiesen

*NERVA:* Schließt rein verstärkende und eingefrorene Kanäle aus.

**KM-555 · NEC · Unterschiedliche Evidenz**

> Die beiden Reizarten einer wirksamen Revision müssen verschieden sein.

*Lean:* `Research.G9.distinct_evidence` · *Geltung:* Deterministische Übergänge und gleiche Wiederholungszahl. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-528 · *Status:* bewiesen

*NERVA:* Eine verdeckte Wahrheitsänderung genügt nicht.

**KM-567 · SUF · Alle Platzbelegungen erreichbar**

> Jede Belegung ist aus jeder Vorgeschichte mit einer gemeinsamen Schreibfolge erreichbar.

*Lean:* `Research.G8.load` · *Geltung:* G8 mit k Plätzen und drei unterscheidbaren Werten. · *Annahmen:* — · *Ziele:* G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* KM-527 · *Status:* bewiesen

*NERVA:* Beweist simultane Belegbarkeit.

**KM-568 · LAW · Selektiver Erhalt**

> Beliebige Folgen von Abrufen und den beiden Ablenkreizen lassen den abgerufenen Inhalt unverändert.

*Lean:* `Research.G8.after_probes` · *Geltung:* Zugelassene G8-Proben. · *Annahmen:* — · *Ziele:* G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* KM-527 · *Status:* bewiesen

*NERVA:* Erfasst nichtdestruktiven Abruf über beliebig viele Schritte.

**KM-570 · NEC · Mindestens drei hoch k Codes**

> Jeder endliche Code, aus dem alle Abrufe möglich sind, benötigt mindestens 3^k Werte.

*Lean:* `Research.Scaling.capacity_G8` · *Geltung:* Alle erreichbaren Zustände, gezielt leere Plätze sind beobachtbar. · *Annahmen:* — · *Ziele:* G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* KM-567 · *Status:* bewiesen

*NERVA:* Zählt unterscheidbare Codes, unabhängig von der Speicherung.

**KM-571 · NEC · Kapazität diskreter Zellen**

> Bei n Zellen mit je q Zuständen gilt 3^k ≤ q^n.

*Lean:* `Research.Scaling.finite_cells` · *Geltung:* Der Abruf hat nur den Zellcode als Zustandsinformation. · *Annahmen:* — · *Ziele:* G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* KM-570 · *Status:* bewiesen

*NERVA:* Keine direkte Bitgrenze für unbegrenzt genaue reelle Werte.

**KM-572 · NEC · Reichweite einer einzelnen Antwort**

> Bei höchstens d direkten Vorgängern sind nach t synchronen Schritten höchstens d^t Quellen einzeln wirksam.

*Lean:* `Research.Scaling.necessary_sources` · *Geltung:* Feste Topologie, sämtliche Abhängigkeiten einschließlich Eigenzustand zählen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* KM-002 · *Status:* bewiesen

*NERVA:* Bei vier Vorgängern und zwei Schritten sind 17 wesentliche Quellen unmöglich.

**KM-573 · IMP · Dauerhafte Blockade**

> Ein bei jedem erreichbaren Schritt erhaltener Startbereich verhindert alle außerhalb liegenden Ziele.

*Lean:* `Research.Scaling.invariant_blocks` · *Geltung:* Deterministisches System mit nachgewiesener Invariante. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Mehr Zeit allein beseitigt die Blockade nicht.

**KM-574 · LAW · Restanteil alter Information**

> Der Rest nach n Schritten beträgt (1−η)^n mal den Anfangswert.

*Lean:* `Research.Scaling.geometric_residue` · *Geltung:* Konstante multiplikative Rekursion ohne Auffrischung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-002 · *Status:* bewiesen

*NERVA:* Liefert die genaue Abhängigkeit von der Lernrate.

**KM-575 · LAW · Langfristiges Abklingen**

> Der Restanteil konvergiert gegen null.

*Lean:* `Research.Scaling.residue_tends_to_zero` · *Geltung:* Reelle Rechnung, 0 < η < 1. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-574 · *Status:* bewiesen

*NERVA:* Keine Aussage über exakte Null nach endlich vielen Schritten.

**KM-576 · IMP · Kontraktion schließt G2 aus**

> Ein wiederholbarer kontrahierender Reiz je Kanal widerlegt G2 bei jeder Systemgröße.

*Lean:* `Research.Scaling.contraction_no_G2` · *Geltung:* Abstand zum Startwert, pro Kanal ein Faktor in [0,1) auf allen erreichbaren Zuständen. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-012 · *Status:* bewiesen

*NERVA:* Gilt nur solange jede zusätzliche Speicherstelle dieselbe Art von Schranke erfüllt.

**KM-577 · LAW · Endlicher Verlust bei gekappter Abnahme**

> Eine obere Schranke und eine feste positive Mindestabnahme bis null liefern eine einheitliche Löschzeit.

*Lean:* `Research.Scaling.clipped_extinction` · *Geltung:* Nichtnegative Folge, einheitliche Anlaufzeit und Kappung bei null. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-002 · *Status:* bewiesen

*NERVA:* Bindet den Horizont an die Dynamik.

**KM-579 · NEC · Beide Eingriffswerte notwendig**

> Ein erfolgreicher fester Plan enthält beide Setzungen von A.

*Lean:* `Research.G12.needs_both` · *Geltung:* Unbekanntes, innerhalb des Versuchs konstantes C. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* KM-531 · *Status:* bewiesen

*NERVA:* Schließt rein passive Beobachtung und einseitige feste Pläne aus.

**KM-582 · NEC · Aufmerksamkeit verlangt Zustandswechsel**

> Zwei Kontexte führen vom selben Ausgangszustand zu verschiedenen Folgezuständen.

*Lean:* `Research.G13.context_change` · *Geltung:* G13 mit positiver Marge. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit · *Hängt ab von:* KM-532 · *Status:* bewiesen

*NERVA:* Schließt einen kontextblinden Leser aus.

**KM-586 · NEC · Zielpräferenz benötigt Verlauf**

> Nach jeder gleichen Wartezeit müssen die beiden Geschichten verschiedene Zustände erzeugen.

*Lean:* `Research.G15.distinct_states` · *Geltung:* G15 bei positiver Marge. · *Annahmen:* — · *Ziele:* G15 Zielbildung · *Hängt ab von:* KM-534 · *Status:* bewiesen

*NERVA:* Zeigt den minimalen Gedächtnisbedarf.

**KM-587 · NEC · Planung braucht unterscheidbare Zwischenzustände**

> Bei gleichem zweitem Auslöser muss der Zwischenzustand die beiden Routen trennen.

*Lean:* `Research.G16.needs_state` · *Geltung:* Zweistufiger G16-Test. · *Annahmen:* — · *Ziele:* G16 Mehrstufige Handlungsplanung · *Hängt ab von:* KM-535 · *Status:* bewiesen

*NERVA:* Ein gespeicherter Unterschied genügt als notwendige Bedingung.

**KM-589 · NEC · Notwendige gemischte Differenz**

> Die beiden positiven XOR-Felder übersteigen zusammen die negativen um mindestens vier Margen.

*Lean:* `Research.Scaling.interaction_required` · *Geltung:* Gemeinsamer erreichbarer Zustand. · *Annahmen:* — · *Ziele:* G17 Logische Rekombination · *Hängt ab von:* KM-536 · *Status:* bewiesen

*NERVA:* Gibt eine quantitative Schranke für nichtadditive Wechselwirkungen.

**KM-590 · IMP · Additive Leser scheitern an XOR**

> Eine Summe zweier beliebiger Einzelfunktionen kann G17 nicht erfüllen.

*Lean:* `Research.Scaling.additive_no_G17` · *Geltung:* Additive Struktur an jedem erreichbaren Zustand. · *Annahmen:* — · *Ziele:* G17 Logische Rekombination · *Hängt ab von:* KM-589 · *Status:* bewiesen

*NERVA:* Zusätzliche getrennte Beiträge genügen nicht.

**KM-592 · NEC · Notwendige Korrekturgröße**

> Der fehlerhafte Prognosewert muss sich um mindestens die Fehlermarge ändern.

*Lean:* `Research.G18.must_change` · *Geltung:* Absolute Fehler relativ zum selben Messwert. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* KM-537 · *Status:* bewiesen

*NERVA:* Erforderliche minimale Plastizität.

**KM-593 · NEC · Erlernte Asymmetrie**

> Mindestens ein erreichbarer Eingang hat verschiedene Ausgangsantworten.

*Lean:* `Research.G20.needs_asymmetry` · *Geltung:* Mindestens zwei zunächst gleichwertige Ausgänge. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-539 · *Status:* bewiesen

*NERVA:* Eine durchgehend symmetrische Dynamik genügt nicht.

**KM-594 · SUF · Zwei Plätze genügen für G9**

> Mit zwei verschiedenen G8-Plätzen ist G9 mit Marge eins und einem Schreibschritt möglich.

*Lean:* `Research.G8.implies_G9` · *Geltung:* Ein Platz geschützt, der andere revidierbar. · *Annahmen:* — · *Ziele:* G8 Selektives Arbeitsgedächtnis, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-527, KM-528 · *Status:* bewiesen

*NERVA:* Bedingte Abhängigkeit mit expliziter Platzanforderung.

**KM-595 · NEC · Abstraktion liefert beständige Übertragung**

> G11 impliziert G10 und G6stable.

*Lean:* `Research.G11.dependencies` · *Geltung:* Gleiche Proben und gleiche Marge. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G10 Hierarchische Repräsentationen, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* KM-530, KM-542 · *Status:* bewiesen

*NERVA:* Verknüpft Trennung und Generalisierung im selben System.

**KM-598 · LAW · Semantisch geprüfte Kanten**

> Jede gespeicherte Kante impliziert die zugehörige Voraussetzung im selben System.

*Lean:* `Research.edge_sound` · *Geltung:* Gemeinsame Marge, weitere Testparameter existenziell. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G3 Assoziation, G4 Vorhersage, G5 kontinuierliches Lernen, G6 Generalisierung, G7 Rekombination, G10 Hierarchische Repräsentationen, G11 Abstraktion und Konzeptbildung, G13 Selektive Aufmerksamkeit, G15 Zielbildung, G16 Mehrstufige Handlungsplanung, G19 Erkennen eigener Wissenslücken, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-046, KM-595, KM-601, KM-602, KM-603, KM-604, KM-605, KM-606 · *Status:* bewiesen

*NERVA:* Ein neuer Pfeil muss durch einen Beweis gedeckt werden.

**KM-599 · LAW · Gültigkeit aller Abhängigkeitspfade**

> Jede Kette geprüfter Implikationen überträgt die Zielaussage auf die Voraussetzung.

*Lean:* `Research.Depends.sound` · *Geltung:* Gleiche Marge auf dem ganzen Pfad. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G3 Assoziation, G4 Vorhersage, G5 kontinuierliches Lernen, G6 Generalisierung, G7 Rekombination, G10 Hierarchische Repräsentationen, G11 Abstraktion und Konzeptbildung, G13 Selektive Aufmerksamkeit, G15 Zielbildung, G16 Mehrstufige Handlungsplanung, G19 Erkennen eigener Wissenslücken, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-598 · *Status:* bewiesen

*NERVA:* Die Karte ist auch über mehrere Schritte auswertbar.

**KM-600 · NEC · Trennung nach Einübung setzt Repräsentation voraus**

> Aus G1after folgt G1 mit derselben Marge.

*Lean:* `Research.G1after.implies_G1` · *Geltung:* Alle Systeme mit dem angegebenen Test und positiver Marge. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-011, KM-541 · *Status:* bewiesen

*NERVA:* Die leere Fortsetzung liefert den erreichbaren Prüfzustand.

**KM-601 · NEC · Hierarchie setzt Repräsentation voraus**

> Aus G10 folgt G1 mit derselben Marge.

*Lean:* `Research.G10.implies_G1` · *Geltung:* Alle Systeme mit dem angegebenen Test und positiver Marge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G10 Hierarchische Repräsentationen · *Hängt ab von:* KM-011, KM-529 · *Status:* bewiesen

*NERVA:* Zwei Varianten mit gleicher Form und unterschiedlicher Klasse liefern die nötige Distanz.

**KM-602 · NEC · Selektive Aufmerksamkeit setzt Repräsentation voraus**

> Aus G13 folgt G1 mit derselben Marge.

*Lean:* `Research.G13.implies_G1` · *Geltung:* Alle Systeme mit dem angegebenen Test und positiver Marge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G13 Selektive Aufmerksamkeit · *Hängt ab von:* KM-011, KM-532 · *Status:* bewiesen

*NERVA:* Bei festem Kontext wird die ausgewählte Komponente variiert.

**KM-603 · NEC · Zielpräferenz setzt Repräsentation voraus**

> Aus G15 folgt G1 mit derselben Marge.

*Lean:* `Research.G15.implies_G1` · *Geltung:* Alle Systeme mit dem angegebenen Test und positiver Marge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G15 Zielbildung · *Hängt ab von:* KM-011, KM-534 · *Status:* bewiesen

*NERVA:* Die beiden Optionen trennen sich nach der vorbereitenden Erfahrung.

**KM-604 · NEC · Zweischrittplanung setzt Repräsentation voraus**

> Aus G16 folgt G1 mit derselben Marge.

*Lean:* `Research.G16.implies_G1` · *Geltung:* Alle Systeme mit dem angegebenen Test und positiver Marge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G16 Mehrstufige Handlungsplanung · *Hängt ab von:* KM-011, KM-535 · *Status:* bewiesen

*NERVA:* Die beiden geplanten Aktionen liefern gegensätzliche Antworten.

**KM-605 · NEC · Kalibrierte Rückfrage setzt Repräsentation voraus**

> Aus G19 folgt G1 mit derselben Marge.

*Lean:* `Research.G19.implies_G1` · *Geltung:* Alle Systeme mit dem angegebenen Test und positiver Marge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-011, KM-538 · *Status:* bewiesen

*NERVA:* Die Rückfragen zum sicheren und unsicheren Fall haben mindestens den geforderten Abstand.

**KM-606 · NEC · Funktionale Spezialisierung setzt Repräsentation voraus**

> Aus G20 folgt G1 mit derselben Marge.

*Lean:* `Research.G20.implies_G1` · *Geltung:* Alle Systeme mit dem angegebenen Test und positiver Marge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-011, KM-539 · *Status:* bewiesen

*NERVA:* Der zugeordnete Ausgang hat einen Vorsprung vor einem anderen Ausgang.

**KM-1169 · LAW · Existenz der Mindestgröße**

> Eine Menge natürlicher Zellzahlen hat genau dann ein kleinstes Element, wenn sie nicht leer ist.

*Lean:* `Research.Scaling.Feasibility.minimum_iff` · *Geltung:* Beliebige Zulässigkeitsmenge mit diskreten Größen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Leere Versuchsbereiche gesondert kennzeichnen.

**KM-1170 · LAW · Verschärfung der Kriterien**

> Bei verschärften Kriterien kann die kleinste zulässige Zellzahl nur steigen oder gleich bleiben.

*Lean:* `Research.Scaling.Feasibility.minimum_order` · *Geltung:* Gleiche Designfamilie und vorhandene Minima. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1169 · *Status:* bewiesen

*NERVA:* Das kombinierte Gate von der Trefferquote trennen.

**KM-1171 · LAW · Pareto-Front**

> Eine nichtleere endliche Kostenmenge enthält einen nicht dominierten Punkt.

*Lean:* `Research.Scaling.Feasibility.frontier_exists` · *Geltung:* Vier natürliche Kostenkomponenten. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehrere geeignete Ressourcenkombinationen erhalten.

**KM-1172 · IMP · Lücken im Größenbereich**

> Ein Prädikat kann bei 512 und 2048 gelten und dazwischen bei 1024 scheitern.

*Lean:* `Research.Scaling.Counterexamples.nonmonotone_size` · *Geltung:* Freies Prädikat auf Zellzahlen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ohne weitere Annahmen keine binäre Suche nach einer Grenze.

**KM-1173 · LAW · Rohbildraum**

> R Adressen mit b Bits ergeben 2 hoch bR mögliche Tupel.

*Lean:* `Research.Scaling.ReceptorInformation.frame_count` · *Geltung:* Volles kartesisches Produkt endlicher Pegelmengen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kombinatorische Obergrenze von empirischer Variation trennen.

**KM-1174 · NEC · Beschränkte Änderungen**

> Die Zahl eindeutig beschreibbarer Fälle ist durch die Summe der nach Trägergröße gewichteten Binomialkoeffizienten begrenzt.

*Lean:* `Research.Scaling.ReceptorInformation.bounded_changes` · *Geltung:* Injektive Beschreibung durch maximal A Adressen mit je q Wahlmöglichkeiten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Aktive Adressen und Raster getrennt erfassen.

**KM-1175 · IMP · Unbeobachtetes Zwischenereignis**

> Zwei unterschiedliche Folgen können an allen geraden Zeitpunkten übereinstimmen.

*Lean:* `Research.Scaling.Counterexamples.sampling_alias` · *Geltung:* Binäre Folgen mit Abtastung bei jedem zweiten Schritt. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Rekonstruktion nur für beobachtete Bilder versprechen.

**KM-1176 · NEC · Inhomogene Gradbudgets**

> Die Kontaktzahl liegt zwischen dem summierten Mindestbedarf und der Summe der Zielbudgets.

*Lean:* `Research.Scaling.Coverage.heterogeneous` · *Geltung:* Jede Kontaktidentität hat eine Quelle und ein Ziel. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Heterogene Populationen und parallele Kontakte korrekt zählen.

**KM-1177 · NEC · Direkte Adressabdeckung**

> Mindestens die aufgerundete Zahl P mal k geteilt durch d an Zielzellen ist erforderlich.

*Lean:* `Research.Scaling.Coverage.target_floor` · *Geltung:* Mindestens k Inzidenzen je Adresse und höchstens d je Ziel bei positivem d. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1176 · *Status:* bewiesen

*NERVA:* Die Formel nur auf die direkte Projektion anwenden.

**KM-1178 · NEC · Zeitlich geteilte Übertragung**

> Im Fenster passt die Gesamtforderung höchstens in die Summe der Kapazitäten aller Zeitschritte.

*Lean:* `Research.Scaling.Coverage.multiplex` · *Geltung:* Einheitliches Kapazitätsbudget je Zeitschritt und erfüllte Nachfrage. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleichzeitige Belegung von wiederholter Nutzung unterscheiden.

**KM-1179 · NEC · Binäre Zellgrenze**

> Die aufgerundete Zweierlogarithmusgrenze der Klassenzahl ist bei injektiver Kodierung notwendig.

*Lean:* `Research.Scaling.DiscreteCapacity.binary_floor` · *Geltung:* Ein Bit je Zelle und keine Seiteninformation. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das verwendete Auslesealphabet benennen.

**KM-1180 · NEC · Begrenzte Rekrutierung**

> Die Zahl getrennt kodierter Fälle ist höchstens die Summe der Binomialkoeffizienten bis zur Aktivitätsgrenze.

*Lean:* `Research.Scaling.DiscreteCapacity.sparse_floor` · *Geltung:* Aktive Zellmengen von beschränkter Größe. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke mit realer Rekrutierung vergleichen.

**KM-1181 · LAW · Zeitliches Raster**

> N Zellen mit B binären Zeitabschnitten haben 2 hoch NB mögliche Raster.

*Lean:* `Research.Scaling.TemporalCapacity.raster_count` · *Geltung:* Alle Bitbelegungen sind als Wörter erlaubt. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Fenster und Abschnittsgröße getrennt messen.

**KM-1182 · LAW · Zeit der ersten Entladung**

> Pro Zelle gibt es B mögliche erste Zeitabschnitte und ein eigenes Symbol für Stille.

*Lean:* `Research.Scaling.TemporalCapacity.onset_count` · *Geltung:* Erste Entladung als einziges Zeitmerkmal. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Stille beim Vergleich der Zeitcodes erhalten.

**KM-1183 · LAW · Ausgeschlossene Zeitcodes**

> Die Zahl zulässiger Wörter ist kleiner als die Zahl aller Bitmuster.

*Lean:* `Research.Scaling.TemporalCapacity.refractory_strict` · *Geltung:* Mindestens zwei Abschnitte und keine unmittelbar benachbarten Entladungen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1181 · *Status:* bewiesen

*NERVA:* Physische Refraktärzeit mit der Abschnittslänge abgleichen.

**KM-1184 · IMP · Gleiche Zahl bei anderer Zeit**

> Zwei verschiedene Zeitfolgen können gleich viele Entladungen besitzen.

*Lean:* `Research.Scaling.TemporalCapacity.same_count` · *Geltung:* Zwei Abschnitte, eine Entladung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Identische Spikes mit mehreren Lesern auswerten.

**KM-1185 · SUF · Eindeutige Fehlerkorrektur**

> Bei Mindestabstand größer als zweimal t gehört jeder Empfang im Radius t zu genau einem gesendeten Wort.

*Lean:* `Research.Scaling.RobustCapacity.corrects` · *Geltung:* Binärer Hamming-Abstand und höchstens t Fehler. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Keine Übertragung auf analoge Störungen ohne eigene Metrik.

**KM-1186 · NEC · Packungsgrenze**

> Die Zahl der Wörter mal Volumen der Fehlerkugel übersteigt den Raum der Bitfolgen nicht.

*Lean:* `Research.Scaling.RobustCapacity.packing` · *Geltung:* Vollständiger Binärraum mit getrennten Radien. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* KM-1185 · *Status:* bewiesen

*NERVA:* Theoretische Störtoleranz des Ausleserasters begrenzen.

**KM-1187 · IMP · Projektionskollision**

> Identische projizierte Werte bleiben für eine gemeinsame deterministische Fortsetzung identisch.

*Lean:* `Research.Scaling.Projection.collision` · *Geltung:* Gleicher Zustand einschließlich aller Spuren und Verzögerungen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Früheste Kollision je Stufe bestimmen.

**KM-1188 · NEC · Unabhängige Achsen**

> Eine injektive reelle lineare Projektion benötigt mindestens so viele Ausgänge wie Eingangsachsen.

*Lean:* `Research.Scaling.Projection.injective_axes` · *Geltung:* Injektivität auf dem gesamten Eingangsraum. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Endliche Reizfamilien getrennt betrachten.

**KM-1189 · IMP · Verlorene Ortsinformation**

> Eine Summenauslese kann zwei durch eine Verschiebung verbundene verschiedene Eingaben nicht trennen.

*Lean:* `Research.Scaling.Projection.position_loss` · *Geltung:* Die Verschiebung permutiert die Komponenten der Antwort. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Räumliche Vorstruktur als Quelle von Invarianz kontrollieren.

**KM-1190 · NEC · Transkript am Schnitt**

> Eine ausschließlich aus c Bits lesende Fortsetzung trennt höchstens 2 hoch c Fälle.

*Lean:* `Research.Scaling.GraphCuts.bit_cut` · *Geltung:* Faktorisierung des gesamten beobachteten Einflusses über den Schnitt. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Umgehungswege und Seiteninformation prüfen.

**KM-1191 · NEC · Einfacher gerichteter Graph**

> Bei N Zellen sind höchstens N·(N−1) gerichtete Kanten möglich.

*Lean:* `Research.Scaling.GraphCuts.simple_limit` · *Geltung:* Keine Schleifen oder mehrfachen Endpunktpaare. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke von Multigraphen abgrenzen.

**KM-1192 · NEC · Kausaler Weg**

> Jeder Zustandsunterschied erfordert eine rechtzeitige Kette lokaler Unterschiede.

*Lean:* `Research.Scaling.Locality.causal_arrival` · *Geltung:* Beim Start nur Quellen verschieden, danach lokale Regel mit positiven Laufzeiten. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den Ausgangszustand bei Eingriffen paaren.

**KM-1193 · NEC · Früheste mögliche Wirkung**

> Die Ankunftszeit liegt über oder auf jeder durch die Kanten respektierten unteren Distanzschranke.

*Lean:* `Research.Scaling.Locality.delay_floor` · *Geltung:* Nichtnegative ganzzahlige Zeit und Distanz null an den Quellen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G12 Kausaler Wissenserwerb · *Hängt ab von:* KM-1192 · *Status:* bewiesen

*NERVA:* Zu kurze Wirkungsfenster identifizieren.

**KM-1194 · IMP · Vollständige Rekrutierung**

> Immer vollständige Rekrutierung lässt genau eine beobachtete Zellmenge zu.

*Lean:* `Research.Scaling.Activity.full_recruitment` · *Geltung:* Nichtleere Testmenge und rein binäre Zellmengenauslese. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitinformation zusätzlich messen.

**KM-1195 · LAW · Redundante Zellkopien**

> Positive Wiederholung desselben Codes erhält die Anzahl der verschiedenen Antworten.

*Lean:* `Research.Scaling.Redundancy.copies` · *Geltung:* Exakte Kopien und endliche Stichprobe. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehr Aktivität allein belegt keinen Kapazitätsgewinn.

**KM-1196 · LAW · Lokale Schwellenbegrenzung**

> Eine geklemmte additive Aktualisierung verbleibt im vorgegebenen Intervall.

*Lean:* `Research.Scaling.Activity.threshold_interval` · *Geltung:* Geordnete Grenzen und reelle Größen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schwelleninvariante getrennt von Funktionsfähigkeit prüfen.

**KM-1197 · LAW · Erhaltung der Zellmasse**

> Die Summe der regionalen Massen entspricht der Zellzahl.

*Lean:* `Research.Scaling.RegionalMass.vertex_total` · *Geltung:* Normierte nichtnegative Anteile jeder Zelle. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Überlappende Felder ohne Doppelzählung auswerten.

**KM-1198 · LAW · Erhaltung der Kontaktmasse**

> Die nach beiden Endpunkten gewichtete Übergangsmatrix summiert sich zur Kontaktzahl.

*Lean:* `Research.Scaling.RegionalMass.edge_total` · *Geltung:* Normierung je Endpunkt und gerichtete Kontaktidentitäten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Regionale Verschaltung trotz Überlappung bilanzieren.

**KM-1199 · NEC · Gleichzeitige Anforderungen**

> Die Summe bedienter Anforderungen überschreitet das gemeinsame Budget nicht.

*Lean:* `Research.Scaling.RegionalCoupling.shared_capacity` · *Geltung:* Vergleichbare Einheiten und gleichzeitige Zuteilung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gemeinsame Wege auf konkurrierende Nutzung prüfen.

**KM-1200 · IMP · Lastabhängiger Bedarf**

> Bei multiplikativem Bedarf genügt die Sehmasse allein nicht als Argument einer Bedarfsfunktion.

*Lean:* `Research.Scaling.RegionalCoupling.no_single_ratio` · *Geltung:* Mindestens zwei mögliche positive Lasten bei gleicher Masse. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kein festes Verhältnis für die Übergangszone vorgeben.

**KM-1201 · IMP · Fehlende Austauschbarkeit**

> In einer einelementigen zulässigen Menge kann kein positiver Massenentzug ausgeglichen werden.

*Lean:* `Research.Scaling.RegionalCoupling.compensation_can_fail` · *Geltung:* Eine feste zulässige Verteilung. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Austauschverhältnisse nur bei beobachteter Substitution schätzen.

**KM-1202 · SUF · Abklingen von Unterschieden**

> Ein nichtnegativer Abstand mit einheitlichem Kontraktionsfaktor unter eins konvergiert gegen null.

*Lean:* `Research.Scaling.Feedback.decay` · *Geltung:* Skalare Vergleichsungleichung bei jedem Schritt. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Voraussetzung für rekurrentes Gewebe separat prüfen.

**KM-1203 · IMP · Gemeinsame Verstärkung**

> Ein positiver gemeinsamer Faktor erhält die strikte Rangfolge.

*Lean:* `Research.Scaling.Feedback.no_inversion` · *Geltung:* Beide verglichenen Antworten werden gleich multipliziert. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontextwechsel mit beiden Richtungen prüfen.

**KM-1204 · LAW · Grenzen des Erhalts**

> Die Überlappung liegt zwischen dem abgeschnittenen Überschuss der Erfolgszahlen über die Fallzahl und der kleineren Erfolgszahl.

*Lean:* `Research.Scaling.Consolidation.retention` · *Geltung:* Zwei Erfolgsmengen über identischen Fällen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erwerb und erhaltene Identitäten separat archivieren.

**KM-1205 · LAW · Begrenztes langsames Register**

> Konvexe Interpolation erhält die Einheitsgrenzen.

*Lean:* `Research.Scaling.Consolidation.weight_box` · *Geltung:* Beide Register und Mischrate im Einheitsintervall. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lokale Gewichtsgrenzen von Abrufstabilität trennen.

**KM-1206 · NEC · Endliches Wachstumsbudget**

> Höchstens der abgerundete Quotient von Budget und Mindestkosten an Ereignissen ist möglich.

*Lean:* `Research.Scaling.Growth.budget` · *Geltung:* Positive Kostenuntergrenze ohne Rückerstattung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kosten pro neuem Kontakt oder Zellereignis dokumentieren.

**KM-1207 · SUF · Plateau diskreter Masse**

> Eine monoton wachsende beschränkte Folge natürlicher Zahlen wird konstant.

*Lean:* `Research.Scaling.Growth.plateau` · *Geltung:* Nicht abnehmende ganzzahlige Masse. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine konstante Zellzahl lässt synaptischen Umbau offen.

**KM-1208 · IMP · Wiederverwendete Ressource**

> Der Wechsel zwischen null und eins hält die Masse beschränkt und erlaubt beliebig viele Zuwächse.

*Lean:* `Research.Scaling.Growth.refund_cycle` · *Geltung:* Zustandswechsel bei jedem Zeitschritt. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleichzeitiges Budget von der Ereigniszahl trennen.

**KM-1209 · LAW · Normierte Potenzfunktion**

> Skalierung des Arguments mit dem Faktor k ändert die Modellantwort um den Faktor k hoch Exponent.

*Lean:* `Research.Scaling.ScalingLaws.ratio` · *Geltung:* Positive Referenz, Basis, Eingabe und Skalierung. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die funktionale Annahme der Fitprüfung offenlegen.

**KM-1210 · LAW · Mehrere Skalierungsfaktoren**

> Das Verhältnis der Produkte ist das Produkt der potenzierten Änderungsfaktoren.

*Lean:* `Research.Scaling.ScalingLaws.factors` · *Geltung:* Endliche positive Eingänge und Skalierungen mit festen Exponenten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Einzelne Faktoren nur bei kontrollierten übrigen Größen interpretieren.

**KM-1211 · IMP · Unbestimmte Fortsetzung**

> Jede endliche Wertetabelle lässt eine schließlich konstante und eine schließlich linear wachsende Fortsetzung zu.

*Lean:* `Research.Scaling.ScalingLaws.unfixed_tail` · *Geltung:* Diskrete Argumente ohne zusätzliche Funktionsannahme. · *Annahmen:* — · *Ziele:* G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwischenwerte und größere Stufen vor der Anpassung zurückhalten.

**KM-1212 · NEC · Zeitliche Reichweite vor Bildeintritt**

> Für Einfluss vor L existiert ein Weg mit höchstens ⌊(L−1)/d⌋ Kanten.

*Lean:* `Research.Temporal.Access.before_image` · *Geltung:* Diskrete Zeit, Mindestlaufzeit d positiv und lokale Ankunftsrelation. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Kantenreichweite aus dem Vorlauf bestimmen.

**KM-1213 · IMP · Erstes Fenster nach Unterbrechung**

> Ohne Direktkontakt ist eine fremde Zielzelle vor 2d für die Ankunft unerreichbar.

*Lean:* `Research.Temporal.Access.after_direct_cut` · *Geltung:* Alle direkten Signalwege zur Zielzelle unterbrochen, Mindestlaufzeit d. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Direkte von mehrstufiger Übertragung trennen.

**KM-1214 · LAW · Später sichtbarer Spike**

> Bei früher Stille erfordert eine nun sichtbare Antwort einen Spike im zusätzlichen Zeitbereich und umgekehrt.

*Lean:* `Research.Temporal.Access.newly_visible` · *Geltung:* Eine unveränderte Spikefolge und halboffene Fenster. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Verlängern der Auslese vom Eingriff in die Reizfolge trennen.

**KM-1215 · SUF · Refraktärkonflikt**

> Ab einem frühen Spike bei t ≥ d ist die Zelle am Zeitpunkt L noch gesperrt, wenn t < L < d + Refraktärdauer.

*Lean:* `Research.Temporal.Access.image_blocked` · *Geltung:* Gleiche Zelle und durchgehende Sperre. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vorzeitige Antworten und Bildantwort getrennt untersuchen.

**KM-1216 · LAW · Zeitliche Summation**

> Eine kürzere Pause erhöht das Potential nach dem zweiten Impuls.

*Lean:* `Research.Temporal.Integration.shorter_gap` · *Geltung:* Exponentielles Leck, positive erste Anregung und Zeitkonstante, kein Reset. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Abstand und Anregung unabhängig variieren.

**KM-1217 · LAW · Zeitkonstante und Restladung**

> Eine längere Zeitkonstante erhöht bei positiver Pause das Potential nach dem zweiten Impuls.

*Lean:* `Research.Temporal.Integration.slower_leak` · *Geltung:* Positiver erster Impuls und exponentielles Leck ohne weitere Eingänge. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Integration mit verschiedenen Membranzeitkonstanten vergleichen.

**KM-1218 · LAW · Integrationsgrenze**

> Die Schwelle θ wird genau bis zum Abstand −τ log((θ−b)/a) erreicht.

*Lean:* `Research.Temporal.Integration.integration_radius` · *Geltung:* Impulse a positiv und b unter θ, positive Zeitkonstante, reine exponentielle Integration. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vorlauf und Koinzidenzfenster dimensional trennen.

**KM-1219 · SUF · Interne Unterscheidung der Reihenfolge**

> Zwei ungleiche positive Impulse lassen bei festem Abstand eine Schwelle zu, die ihre Reihenfolgen unterscheidet.

*Lean:* `Research.Temporal.Integration.ordered_spikes` · *Geltung:* Positive Pause, exponentielles Leck und frei wählbare Schwelle. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine interne Zeitwirkung kann schon vor dem Lernen bestehen.

**KM-1220 · NEC · Direkte Koinzidenz aus Restladung**

> Beim Feuern ist die Schwelle höchstens Restladung plus Zahl der Beiträge mal deren gemeinsame Obergrenze.

*Lean:* `Research.Temporal.Integration.coincidence_floor` · *Geltung:* Endliche Menge additiver, bereits gedämpfter Beiträge. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine zu geringe gleichzeitige Ladung von fehlenden Wegen unterscheiden.

**KM-1221 · SUF · Geteilter dritter Impuls**

> Zwei gleichzeitige Impulse mit Summe ab 0,91 erreichen nach 200 µs mit einem Impuls von 0,2 die Schwelle eins.

*Lean:* `Research.Temporal.Integration.background_assist` · *Geltung:* Zeitkonstante 4000 µs, kein vorzeitiger Reset, reelle Summation. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitpunkt der Lerngelegenheit konkret prüfen.

**KM-1222 · SUF · Gleiche Eingänge bei verschiedenen Laufzeiten**

> Zwei simultane Ladungen erreichen die Schwelle eins, mit einer Zeitkonstante Abstand bleiben sie darunter.

*Lean:* `Research.Temporal.Integration.internal_selectivity` · *Geltung:* Gewichtssumme ab eins und Einzelgewichte höchstens 0,6, kein Restpotential. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vorstrukturierte Koinzidenz ohne zeitliche Auslese testen.

**KM-1223 · LAW · Kontakt im Paarfenster**

> Eine positive Kettentiefe mit strikt früher Paarung existiert genau dann, wenn die letzte strikt frühe nominelle Ankunft positiver Tiefe ins Fenster fällt.

*Lean:* `Research.Temporal.Plasticity.possible_depth` · *Geltung:* Gleiche positive Verzögerung je Kante, keine zusätzliche Wartezeit. · *Annahmen:* — · *Ziele:* G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den unterstützten Tiefenbereich der Lernregel bestimmen.

**KM-1224 · LAW · Neuer Schwellenübertritt**

> Ein unterschwelliger Kontakt erreicht die Schwelle genau mit gültigem frühem Paar, hinreichender Gewichtsgrenze und hinreichendem Zuwachs.

*Lean:* `Research.Temporal.Plasticity.new_crossing` · *Geltung:* Ein einzelner gekappter positiver Schritt. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gelegenheit, Plastizität und Wirkung getrennt messen.

**KM-1225 · NEC · Begrenzte Änderung**

> Nach n Updates liegt das Gewicht höchstens n Schrittgrenzen über seinem Anfangswert.

*Lean:* `Research.Temporal.Plasticity.accumulation` · *Geltung:* Einheitliche obere Zuwachsschranke pro Update. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zahl wirksamer Kontaktupdates erfassen.

**KM-1226 · SUF · Ausreichende Paarzahl**

> Ein positiver Mindestzuwachs bis zur Schwelle genügt bei ausreichendem Paarbudget und monotonem Verlauf zum Erreichen der Schwelle.

*Lean:* `Research.Temporal.Plasticity.reaches_by` · *Geltung:* Mindestschritt bis zur Schwelle, anschließend kein Verlust. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei Depression ist die Voraussetzung neu zu prüfen.

**KM-1227 · SUF · Erworbene Antwort auf Koinzidenz**

> Nach 16 wirksamen Paarungen entsteht eine zuvor fehlende simultane Antwort, während die versetzte ausbleibt.

*Lean:* `Research.Temporal.Plasticity.acquired_selectivity` · *Geltung:* Schwelle eins, 4000 µs Pause und Zeitkonstante, Start je 0,455 bis 0,485, Schritt höchstens je 0,0051, Summe monoton mit Zuwachs mindestens 0,009 unter eins. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* KM-1222, KM-1225, KM-1226 · *Status:* bewiesen

*NERVA:* Ein bedingtes Lernmodell für den kleinen Kontrollkreis prüfen.

**KM-1228 · LAW · Leerer Erwerbsnenner**

> Die Retention neuer Fälle ist genau ohne neue Treffer undefiniert.

*Lean:* `Research.Temporal.Acquisition.undefined_iff` · *Geltung:* Identische Fallmenge vor und nach dem Erwerb. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei leerem Nenner keine Erfolgsrate melden.

**KM-1229 · LAW · Grenzen des Erhalts neuer Fälle**

> Die Zahl erhaltener neuer Fälle liegt zwischen dem positiven Teil der Überschneidungsuntergrenze und der kleineren Treffermenge.

*Lean:* `Research.Temporal.Acquisition.survival_bounds` · *Geltung:* Endliche Fallmenge, neue Treffer und spätere Treffer auf derselben Grundmenge. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den Schnitt der Fallidentitäten auswerten.

**KM-1230 · IMP · Gleiche Trefferzahlen**

> Bei gleicher Trefferzahl und gleichem Ausgang können null oder ein neuer Treffer vorliegen.

*Lean:* `Research.Temporal.Acquisition.equal_totals_different_acquisition` · *Geltung:* Zwei Fälle mit verschiedenen Identitäten. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Neue Fähigkeiten fallweise bilanzieren.

**KM-1231 · LAW · Gepaarter Überschuss**

> Die Differenz der Erfolge zweier Arme ist gleich der Differenz ihrer exklusiven Erfolge.

*Lean:* `Research.Temporal.Acquisition.paired_excess` · *Geltung:* Fallweise Paarung der Treffermengen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gewinne und Verluste zwischen den Kontrollen zeigen.

**KM-1232 · IMP · Ausfall des gemeinsamen Kriteriums**

> Zwei getrennte Erfolgsquoten von je mindestens der Hälfte lassen einen leeren gemeinsamen Erfolg zu.

*Lean:* `Research.Temporal.Acquisition.marginal_only` · *Geltung:* Endliche Gegenkonstruktion mit zwei Einheiten. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erwerb und Erhalt auf denselben Einheiten prüfen.

**KM-1233 · LAW · Isotrope Verdichtung**

> Bei Längenfaktor c bleibt die Dichte genau beim Massenfaktor c³ erhalten.

*Lean:* `Research.Allometry.Geometry.same_density_iff` · *Geltung:* Positive Anfangsmasse, positives Volumen und positive isotrope Streckung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kantenlänge aus der gewünschten mittleren Dichte herleiten.

**KM-1234 · SUF · Kubische Streckung**

> Die Streckung um die Kubikwurzel des Massenfaktors erhält die mittlere Dichte.

*Lean:* `Research.Allometry.Geometry.constant_density` · *Geltung:* Positive Masse, positives Volumen und positiver Massenfaktor. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1233 · *Status:* bewiesen

*NERVA:* Größen mit konstanter Dichte vergleichen.

**KM-1235 · LAW · Festes Volumen**

> Das Dichteverhältnis ist bei festem Volumen der Massenfaktor.

*Lean:* `Research.Allometry.Geometry.fixed_volume` · *Geltung:* Positive Anfangsmasse und positives Volumen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Dichteänderung und Längenzuwachs trennen.

**KM-1236 · LAW · Mitwachsender Radius**

> Die gleiche Streckung von Abstand und Radius erhält das Nachbarschaftsprädikat.

*Lean:* `Research.Allometry.Geometry.neighborhood_preserved` · *Geltung:* Positiver Längenfaktor, unveränderte Paare. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Geometrische Kontrolle der lokalen Reichweite definieren.

**KM-1237 · LAW · Fester Radius**

> Eine gestreckte Entfernung liegt genau dann im festen Radius, wenn der ursprüngliche Abstand den durch den Faktor geteilten Radius nicht übersteigt.

*Lean:* `Research.Allometry.Geometry.reaches_fixed_radius` · *Geltung:* Positive isotrope Streckung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Einzugsbereiche bei wachsendem Volumen auswerten.

**KM-1238 · LAW · Zeitgrenze unter Streckung**

> Die ideale Laufzeit liegt genau unter dem Fenster, wenn die Streckung unter der aus Zeitreserve, Geschwindigkeit und Weglänge berechneten Grenze bleibt.

*Lean:* `Research.Allometry.Geometry.deadline` · *Geltung:* Positive Geschwindigkeit, positive Weglänge, feste Hopzahl und Grundlaufzeit. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Laufzeitkosten vor und nach räumlicher Skalierung vergleichen.

**KM-1239 · LAW · Laufzeitkontrolle**

> Gleiches Skalieren von Länge und Geschwindigkeit erhält auch die aufgerundete Laufzeit.

*Lean:* `Research.Allometry.Geometry.scaled_speed` · *Geltung:* Einheitlicher positiver Faktor und reelle Rechnung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den Längeneffekt der Fortleitung kontrollieren.

**KM-1240 · LAW · Rundungsverlust pro Weg**

> Die Summe einzeln aufgerundeter Laufzeiten liegt mindestens beim idealen Wert und weniger als eine Zeiteinheit je Kante darüber.

*Lean:* `Research.Allometry.Geometry.rounded_transit` · *Geltung:* Nichtleerer endlicher Weg und unveränderte Grundzeiten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein ganzzahliges Zeitfenster mit Rundungsreserve prüfen.

**KM-1241 · LAW · Kontaktanteil bei festem Grad**

> Der Quotient S geteilt durch N(N−1) beträgt bei gleichem Eingangsgrad d genau d/(N−1).

*Lean:* `Research.Allometry.Wiring.edge_fraction` · *Geltung:* Mindestens zwei Zellen und reguläre Kontaktzählung. Als Anteil nur für einfache gerichtete Graphen ohne Schleifen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Grad und Verbindungsdichte unterscheiden.

**KM-1242 · LAW · Aktive direkte Quellen**

> Die mittlere Zahl belegter aktiver Eingänge ist m·d/n.

*Lean:* `Research.Allometry.Wiring.uniform_access` · *Geltung:* Alle n möglichen Quellen gleich oft vertreten, d Kontakte pro Versuch im Mittel und m aktive Quellen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die balancierte Belegung als Vergleich zur lokalen Platzierung verwenden.

**KM-1243 · LAW · Verdünnung bei gleichem Grad**

> Bei fester aktiver Quellzahl und festem Grad sinkt m·d/n mit wachsendem n streng.

*Lean:* `Research.Allometry.Wiring.dilution` · *Geltung:* Positive Größen im balancierten Modell. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Übertragung bei wenigen aktiven Quellen und größerem Gewebe testen.

**KM-1244 · LAW · Kompensation durch Grad**

> Gleiches Skalieren von Kandidatenzahl und Grad erhält m·d/n.

*Lean:* `Research.Allometry.Wiring.proportional_degree` · *Geltung:* Positiver Faktor, feste aktive Quellzahl. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontaktkosten der Kompensation dokumentieren.

**KM-1245 · NEC · Begrenzte Direktversorgung**

> Die Zahl der Ziele mit mindestens h Kontakten mal h liegt höchstens beim gesamten Kontaktbudget.

*Lean:* `Research.Allometry.Wiring.fewer_dense_targets` · *Geltung:* Endliche nichtnegative Kontaktzählung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleichzeitig erreichbare Koinzidenzen begrenzen.

**KM-1246 · LAW · Anteil und heterogenes Wachstum**

> Ein Massenanteil wächst genau dann, wenn sein regionaler Faktor den nach Masse gewichteten mittleren Faktor übersteigt.

*Lean:* `Research.Allometry.RegionalGrowth.share_gain` · *Geltung:* Positive lokale Ausgangsmasse und positive Gesamtsummen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den Zuwachs jedes weichen Feldes relativ zur Gesamtmasse angeben.

**KM-1247 · LAW · Einheitlicher Zuwachs**

> Ein gemeinsamer positiver Wachstumsfaktor erhält alle Massenanteile.

*Lean:* `Research.Allometry.RegionalGrowth.unchanged_uniform` · *Geltung:* Feste Bezugsmenge und einheitlicher Faktor. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine proportionale Kontrolle für regionales Wachstum angeben.

**KM-1248 · LAW · Relative Allometrie**

> Das Verhältnis zweier regionaler Massen ändert sich um k hoch Exponentendifferenz.

*Lean:* `Research.Allometry.RegionalGrowth.relative_growth` · *Geltung:* Positive normierte Größen und zwei angenommene Potenzgesetze. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Relative Allometrie als bedingte Vergleichsfunktion testen.

**KM-1249 · SUF · Größerer Exponent**

> Bei Expansion erhöht ein größerer Exponent der ersten Region ihr Massenverhältnis zur zweiten.

*Lean:* `Research.Allometry.RegionalGrowth.faster_region` · *Geltung:* Positives Potenzmodell mit gemeinsamem Faktor größer eins. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1248 · *Status:* bewiesen

*NERVA:* Die Richtung eines vorhergesagten Verhältniswechsels prüfen.

**KM-1250 · LAW · Verkettete Potenzbeziehungen**

> Durch Hintereinanderschalten normierter Potenzgesetze multiplizieren sich deren Exponenten.

*Lean:* `Research.Allometry.RegionalGrowth.compose_power` · *Geltung:* Positiver Eingang mit Referenzwert eins. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehrstufige Referenzbeziehungen konsistent definieren.

**KM-1251 · LAW · Geteiltes Regionalbudget**

> Zwei Intervalle erlauben eine exakte Aufteilung genau bei geordneten Grenzen und einer Summe zwischen beiden Grenzsummen.

*Lean:* `Research.Allometry.Relations.split_feasible` · *Geltung:* Zwei kontinuierliche reelle Massen unter einem festen Gesamtbudget. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Widersprüchliche Varianten vor der Simulation erkennen.

**KM-1252 · LAW · Rückweg zweier Potenzrelationen**

> In logarithmischen Koordinaten ist der Rundlauf affin mit dem Produkt der Exponenten als Steigung.

*Lean:* `Research.Allometry.Relations.log_roundtrip` · *Geltung:* Positive normierte Variablen und Faktoren. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zirkuläre Referenzvorgaben prüfen.

**KM-1253 · LAW · Positive Lösung des Rundlaufs**

> Bei Exponentenprodukt ungleich eins gibt es genau einen positiven Fixpunkt mit expliziter Exponentialform.

*Lean:* `Research.Allometry.Relations.positive_fixed` · *Geltung:* Zwei verkettete positive Potenzrelationen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1252 · *Status:* bewiesen

*NERVA:* Kontinuierliche Lösbarkeit vor einer Rundung prüfen.

**KM-1254 · LAW · Widerspruch bei Einheitssteigung**

> Ein affiner Schritt mit Steigung eins hat genau bei verschwindendem Versatz einen Fixpunkt.

*Lean:* `Research.Allometry.Relations.unit_consistency` · *Geltung:* Reeller logarithmischer Zustand. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gegenseitig inkompatible Referenzfaktoren erkennen.

**KM-1255 · SUF · Stabilität der Iteration**

> Bei Steigungsbetrag unter eins geht der absolute Fixpunktfehler gegen null.

*Lean:* `Research.Allometry.Relations.iteration_converges` · *Geltung:* Feste affine Iteration mit vorgegebenem Fixpunkt. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Stabilität einer ausdrücklich definierten Nachführung prüfen.

**KM-1256 · IMP · Lösbarkeit ohne Beruhigung**

> Eine affine Abbildung kann einen Fixpunkt haben und zwei andere Zustände periodisch vertauschen.

*Lean:* `Research.Allometry.Relations.feasible_oscillation` · *Geltung:* Steigung minus eins ohne Versatz. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Existenz einer Lösung und die Laufzeitdynamik getrennt prüfen.

**KM-1257 · LAW · Änderung einer Kantenlänge**

> Der Betrag der Abstandsänderung ist höchstens die Summe der beiden Ortsänderungen.

*Lean:* `Research.AESM.DynamicGeometry.displacement` · *Geltung:* Euklidische Positionen zweier fester Identitäten in drei Dimensionen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Längenänderung und Wechsel der Endpunkte auseinanderhalten.

**KM-1258 · SUF · Geometrische Reserve**

> Eine Distanzreserve von zwei maximalen Einzelbewegungen erhält die Reichweite.

*Lean:* `Research.AESM.DynamicGeometry.retained_radius` · *Geltung:* Gleiche beiden Endpunkte, obere Schranke pro Ortsänderung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1257 · *Status:* bewiesen

*NERVA:* Die Stabilität von Kandidatenmengen gegen Bewegung prüfen.

**KM-1259 · NEC · Entfernung einer Zelle**

> Eine nicht mehr lebende Zelle kann in einem gültigen Graphen an keinem aktiven Kontakt beteiligt sein.

*Lean:* `Research.AESM.DynamicGeometry.endpoints_live` · *Geltung:* Beide Kontaktenden müssen zur aktuellen Zellmenge gehören. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei Stilllegung alle betroffenen Kontakte bilanzieren.

**KM-1260 · LAW · Kontaktumsatz**

> Neue und verbleibende Kontaktzahlen folgen einer exakten Bestandsbilanz.

*Lean:* `Research.AESM.StructuralPlasticity.turnover` · *Geltung:* Nur aktive Kontakte werden entfernt, neue Identitäten sind frisch. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Abbau und Bildung zusätzlich zum Nettowachstum ausweisen.

**KM-1261 · LAW · Zulässige Neuanlage**

> Die Zahl neuer Kontakte passt genau in die freien und die durch Abbau frei werdenden Plätze.

*Lean:* `Research.AESM.StructuralPlasticity.local_capacity` · *Geltung:* Endliche Menge mit eindeutigen Kontaktkennungen, kein paralleles Wiederverwenden einer Kennung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1260 · *Status:* bewiesen

*NERVA:* Lokale Gradgrenzen auch bei gleichzeitigen Änderungen prüfen.

**KM-1262 · LAW · Ortsbezogene Kontaktbilanz**

> Die Einschränkung auf ein Ziel und die Erneuerung der Kontaktmenge sind vertauschbar.

*Lean:* `Research.AESM.StructuralPlasticity.local_turnover` · *Geltung:* Gleiche Zielabbildung auf unveränderten Identitäten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zellweise Eingangsgrade aus getrennten Änderungen rekonstruieren.

**KM-1263 · SUF · Gültigkeit nach Strukturänderung**

> Bei unveränderten übrigen Daten bleiben die Endpunkte lebend und die Verzögerungen positiv, wenn jeder neue Kontakt diese Bedingungen erfüllt.

*Lean:* `Research.AESM.StructuralPlasticity.valid_after` · *Geltung:* Gültiger Ausgangsgraph und Änderung nur der Kontaktmenge. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nach jedem Entwicklungsschritt die neuen Kontakte prüfen.

**KM-1264 · IMP · Verdeckter Strukturverlust**

> Die Zahl der Kontakte kann erhalten bleiben, obwohl alle ursprünglichen Kontakte verschwunden sind.

*Lean:* `Research.AESM.StructuralPlasticity.identical_count` · *Geltung:* Austausch einer einzigen Kontaktidentität. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei Gedächtnisprüfungen individuelle Strukturen verfolgen.

**KM-1265 · SUF · Zulässige Laufzeiten**

> Ein begrenzter Schritt in Richtung eines lokalen zulässigen Werts verlässt das gemeinsame Intervall nicht.

*Lean:* `Research.AESM.ConductionPlasticity.delay_box` · *Geltung:* Ganzzahlige Verzögerungen und Schrittweite, kein Überschreiten des Zielwerts. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine positive Untergrenze auch nach Anpassung erhalten.

**KM-1266 · LAW · Abstand nach Anpassung**

> Der neue Laufzeitabstand entspricht dem alten Abstand abzüglich Schrittweite, mindestens null.

*Lean:* `Research.AESM.ConductionPlasticity.gap_after` · *Geltung:* Ganzzahlige Anpassung ohne Überschreiten. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbleibende zeitliche Fehlanpassung im Vergleichsmodell berechnen.

**KM-1267 · LAW · Fester Zeitbezug**

> Bei unverändertem Ziel und konstanter Schrittweite sinkt die Lücke nach n Schritten um bis zu n Schrittweiten bis auf null.

*Lean:* `Research.AESM.ConductionPlasticity.fixed_target` · *Geltung:* Tatsächlich ausgeführte Anpassungen und unveränderter Bezug. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-1266 · *Status:* bewiesen

*NERVA:* Wechselnde lokale Zeitbezüge oder abgelehnte Anpassungen gesondert untersuchen.

**KM-1268 · LAW · Festlegung beim Senden**

> Übereinstimmende Zustände beim Senden erzeugen denselben Zielort, Ankunftszeitpunkt und dieselbe Amplitude, auch wenn spätere Graphen differieren.

*Lean:* `Research.AESM.ConductionPlasticity.frozen_packet` · *Geltung:* Die Paketbildung verwendet ausschließlich den Sendezustand und dieselbe lokale Verstärkungsfunktion. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Rückwirkende Änderungen an bereits laufenden Ereignissen ausschließen.

**KM-1269 · NEC · Kausale Paketlaufzeit**

> Ein auf einem aktiven Kontakt erzeugtes Paket hat einen strikt späteren Ankunftszeitpunkt.

*Lean:* `Research.AESM.ConductionPlasticity.strictly_later` · *Geltung:* Positiver ganzzahliger Aufschub in einem gültigen Graphen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Null-Laufzeiten in der Ausführung ausschließen.

**KM-1270 · LAW · Überholen im selben Kanal**

> Eine spätere Sendung kommt genau dann früher an, wenn ihre Laufzeit plus Sendeabstand kleiner als die frühere Laufzeit ist.

*Lean:* `Research.AESM.ConductionPlasticity.overtaking` · *Geltung:* Die Laufzeit steht beim jeweiligen Senden fest. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ereignisse nach Ankunftstermin verarbeiten.

**KM-1271 · NEC · Finanzierbare Masse**

> Bei positiver Mindestwartung je Einheit ist ihre gleichzeitig vollständig bezahlte Zahl höchstens Speicherkapazität geteilt durch Mindestwartung.

*Lean:* `Research.AESM.EnergeticStability.paid_mass` · *Geltung:* Ein gedeckelter lokaler Vorrat und tatsächlich bezahlte Wartung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ungedeckte Aktivität nicht als finanzierte Masse zählen.

**KM-1272 · NEC · Kumulierte Entwicklungskosten**

> Die Zahl bezahlter Ereignisse ist durch Anfangsvorrat plus gesamten Zufluss geteilt durch Mindestkosten beschränkt.

*Lean:* `Research.AESM.EnergeticStability.cumulative_events` · *Geltung:* Positive Mindestkosten und tatsächlich gedeckte Ereignisse im endlichen Horizont. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wachstum bei erneuerbaren Ressourcen zeitbezogen ausweisen.

**KM-1273 · NEC · Grenze eines Dauermangels**

> Ein positiver Mindestüberschuss der Ausgaben über den Zufluss ist höchstens Anfangsvorrat geteilt durch diesen Überschuss viele Fenster lang finanzierbar.

*Lean:* `Research.AESM.EnergeticStability.deficit_horizon` · *Geltung:* Lokale nichtnegative Bilanz ohne Kredit. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Fehlende Kostendeckung von physiologischer Stille unterscheiden.

**KM-1274 · SUF · Gleichgewicht mit Überlauf**

> Bei konstantem Zufluss ab Höhe der bezahlbaren Ausgaben bleibt der Zustand Kapazität minus Ausgaben konstant.

*Lean:* `Research.AESM.EnergeticStability.saturated_step` · *Geltung:* Gleichbleibender Nachschub und Ausgaben, passender Anfangszustand. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den Gleichgewichtswert eines isolierten Vorrats prüfen.

**KM-1275 · IMP · Unbegrenzte Zahl finanzierter Geburten**

> Ein Vorrat von höchstens eins kann bei Erneuerung pro Fenster dauerhaft eine weitere bezahlte Einheit ermöglichen.

*Lean:* `Research.AESM.EnergeticStability.renewable_unbounded` · *Geltung:* Eine Einheit Nachschub und eine Einheit Ausgabe je Fenster, keine laufende Wartung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wachstumsgrenzen erfordern weitere Voraussetzungen.

**KM-1276 · IMP · Zyklus trotz Speichergrenze**

> Ein zulässiger Vorrat kann bei konstantem Zufluss in einem Zweierzyklus zwischen null und eins wechseln.

*Lean:* `Research.AESM.EnergeticStability.recharge_cycle` · *Geltung:* Zahlung hängt vom vorherigen Vorrat ab. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beschränktheit und Beruhigung getrennt prüfen.

**KM-1277 · LAW · Nichtnegative lokale Bilanz**

> Der Vorrat bleibt zwischen null und Kapazität.

*Lean:* `Research.AESM.ResourceDynamics.store_box` · *Geltung:* Start im Intervall und Ausgaben höchstens in Höhe des nach Auffüllung verfügbaren Vorrats. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Jeden lokalen Kontostand überprüfen.

**KM-1278 · LAW · Bilanz über mehrere Fenster**

> Endvorrat plus bezahlte Ausgaben und Überlauf entsprechen Anfangsvorrat plus Zuflüssen.

*Lean:* `Research.AESM.ResourceDynamics.balance` · *Geltung:* Fester Speicher mit Auffüllung vor der Zahlung und getrenntem Überlauf. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ausgaben und nicht angenommene Zufuhr getrennt protokollieren.

**KM-1279 · IMP · Globale Deckung ohne lokale Deckung**

> Die Summe der Vorräte kann den Preis decken, während der zahlende Ort zu wenig besitzt.

*Lean:* `Research.AESM.ResourceDynamics.global_not_local` · *Geltung:* Zwei getrennte lokale Konten ohne Übertragung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lokale Ablehnungen trotz globaler Reserve zulassen.

**KM-1280 · LAW · Teildeckung einer Pflichtausgabe**

> Zahlung plus Restvorrat entspricht dem Vorrat und Zahlung plus Fehlbetrag der Anforderung.

*Lean:* `Research.AESM.ResourceDynamics.partial_payment` · *Geltung:* Ganzzahlige positive oder verschwindende Mittel und Forderungen, Mindestwert als Zahlung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Pflichtkosten ohne fiktiven Kredit führen.

**KM-1281 · LAW · Optionale Ausgabe nach Wartung**

> Eine positive Entwicklungsausgabe passt nach einer Pflichtausgabe genau bei gemeinsamer Deckung.

*Lean:* `Research.AESM.ResourceDynamics.optional_after` · *Geltung:* Sättigende Abbuchung der vorherigen Pflichtausgabe. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Reihenfolge der Zahlungen festhalten.

**KM-1282 · NEC · Begrenzte gemeinsame Versorgung**

> Die Summe aller empfangenen Übertragungen übersteigt die Summe der Reservoirbudgets nicht.

*Lean:* `Research.AESM.ResourceDynamics.shared_reservoir` · *Geltung:* Jedes Reservoir verteilt höchstens seine Mittel, endliche Zell- und Quellenmengen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Übertragungen nicht als zusätzliche Energiequellen buchen.

**KM-1283 · LAW · Erhalt bei Übertragung**

> Die Übertragung des Minimums aus Vorrat, Freiraum und lokalem Limit erhält die Summe beider Konten und die Empfängergrenze.

*Lean:* `Research.AESM.ResourceDynamics.exchange` · *Geltung:* Ganzzahlige Ressourcen und gültiger Ausgangsbestand. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gemeinsame Quellen ohne Vermehrung modellieren.

**KM-1284 · LAW · Ausbleibender Transfer**

> Die Übertragung ist genau bei leerer Quelle, verschwindendem Limit oder fehlendem Freiraum null.

*Lean:* `Research.AESM.ResourceDynamics.excluded_or_full` · *Geltung:* Wahl der maximal zulässigen Übertragung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Räumliche Begrenzung, Erschöpfung und volle Empfänger unterscheiden.

**KM-1285 · SUF · Abgelehnte Strukturänderung**

> Nach einer vollständig abgelehnten optionalen Zahlung bleibt ein günstigerer bezahlbarer Antrag finanzierbar.

*Lean:* `Research.AESM.ResourceDynamics.rejection_preserves` · *Geltung:* Keine Reservierung, keine weiteren Ausgaben dazwischen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ablehnung und teilbezahlte Pflichtleistung unterschiedlich behandeln.

**KM-1286 · LAW · Kosten eines Signalwegs**

> Die Summe der Bau- und Wartungskosten zerfällt in Beiträge der Kontaktzahl und der summierten gerundeten Längen zuzüglich weiterer Kosten.

*Lean:* `Research.AESM.WiringEconomy.path_bill` · *Geltung:* Gleich viele Wartungsfenster pro Kontakt, feste Modellpreise. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Länge, Grad und Einsatzdauer getrennt vergleichen.

**KM-1287 · SUF · Möglicher Vorteil der Fernverbindung**

> Ein direkter Kontakt spart gegenüber zwei Kontakten über einen Zwischenpunkt mindestens einen festen Bau- und Wartungsanteil.

*Lean:* `Research.AESM.WiringEconomy.direct_saving` · *Geltung:* Euklidische Länge, Aufrundung pro Kontakt und gleiche Wartungsdauer, keine Zusatzkosten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lange Kontakte im Vergleich zum gesamten alternativen Weg bewerten.

**KM-1288 · LAW · Umkehr des Kostenvorteils**

> Bei gleicher gerundeter Summenlänge kehren zusätzliche direkte Kosten oberhalb des eingesparten Festanteils den Vergleich um.

*Lean:* `Research.AESM.WiringEconomy.reversed_saving` · *Geltung:* Gleiche Wartungsdauer und getrennte sonstige Kosten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verkehr, Leitungsänderungen und Verstärkung als mögliche Belastungen erfassen.

**KM-1289 · LAW · Relativer Ertrag**

> Für positive Nenner entscheidet der Vergleich der Kreuzprodukte über die Rangfolge zweier Erträge je Kosteneinheit.

*Lean:* `Research.AESM.WiringEconomy.break_even` · *Geltung:* Getrennt beobachtete Erträge und vergleichbare Kosten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Externe Bewertung von der lokalen Lernregel trennen.

**KM-1290 · IMP · Teurer und dennoch effizienter**

> Eine teurere Variante kann mehr beobachteten Ertrag pro Einheit liefern.

*Lean:* `Research.AESM.WiringEconomy.costly_preferred` · *Geltung:* Konkrete positive Zahlen ohne Annahme eines Wirkmechanismus. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die günstigste Variante nicht von vornherein bevorzugen.

**KM-1291 · LAW · Getrennte neue Antwortzellen**

> Neue A- und neue B-Fälle besitzen disjunkte Zellidentitäten.

*Lean:* `Research.AESM.GrowthEfficiency.new_disjoint` · *Geltung:* B verlangt vorherige Stille bei beiden Reizen auch nach dem ersten Erwerb. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zählung des zweiten Erwerbs vor Wiederverwendung einer A-Zelle schützen.

**KM-1292 · LAW · Gemeinsamer robuster Erwerb**

> Das Minimum der robusten Zellzahlen ist genau dann positiv, wenn beide Richtungen mindestens eine robuste Antwort besitzen.

*Lean:* `Research.AESM.GrowthEfficiency.joint_iff` · *Geltung:* Gemeinsame Sitzung mit selektiven Identitäten bis zur Störung und Ausfallprobe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den gemeinsamen Endpunkt je Sitzung auswerten.

**KM-1293 · NEC · Mindestzahl getesteter Zellen**

> Das Doppelte der kleineren robusten Gruppe ist höchstens die Zahl der geprüften Identitäten.

*Lean:* `Research.AESM.GrowthEfficiency.recruitment_budget` · *Geltung:* Beide Gruppen stammen aus derselben endlichen Auswertungsmenge und haben disjunkten Neuerwerb. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1291 · *Status:* bewiesen

*NERVA:* Zählgrenzen bei verschiedenen Zellzahlen prüfen.

**KM-1294 · LAW · Produktivität eines Zuwachses**

> Ertrag pro Masse steigt genau dann, wenn Ertragsänderung mal Anfangsmasse größer ist als Massenzuwachs mal Anfangsertrag.

*Lean:* `Research.AESM.GrowthEfficiency.marginal_gain` · *Geltung:* Positive Anfangs- und Endmasse und identische Ertragsdefinition. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1289 · *Status:* bewiesen

*NERVA:* Mehr Treffer und verbesserte Effizienz auseinanderhalten.

**KM-1295 · IMP · Rangwechsel bei Unterdeckung**

> Ertrag je angeforderter und je bezahlter Einheit können zwei Varianten entgegengesetzt ordnen.

*Lean:* `Research.AESM.GrowthEfficiency.demand_not_spent` · *Geltung:* Positive Forderungen und teilweise ungedeckte Zahlungen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beide Nenner und die Unterdeckung separat ausweisen.

**KM-1296 · LAW · Lokale Bestätigungen**

> Bei freiem Platz und ausreichenden Mitteln genügen genau so viele weitere bestätigte Ereignisse wie bis zur Schwelle fehlen.

*Lean:* `Research.AESM.PathSelfOrganization.delayed_admission` · *Geltung:* Einzelner zulässiger Kandidat ohne Abklingen und konkurrierende Gewinner. · *Annahmen:* — · *Ziele:* G3 Assoziation, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bestätigungszeit und Wartezeit auf Mittel trennen.

**KM-1297 · SUF · Entstehender Anschluss**

> Eine erste Kante bei Absendung und eine zweite zum Zeitpunkt der ersten Ankunft genügen für eine zweistufige nominale Route.

*Lean:* `Research.AESM.PathSelfOrganization.two_stage` · *Geltung:* Gültige dynamische Graphen und passende Endpunkte. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Kontaktzeitpunkte auf einem mutmaßlichen Pfad prüfen.

**KM-1298 · IMP · Geschlossener Ausgangsbereich**

> Ohne austretende Kante in jedem Zeitschritt erreicht keine Ankunft von innen ein äußeres Ziel.

*Lean:* `Research.AESM.PathSelfOrganization.closed_cut` · *Geltung:* Zeitabhängiger Graph und fester Schnitt, nur die betrachtete Quelle. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Umgehungswege bei kausalen Eingriffen ausschließen.

**KM-1299 · LAW · Reichweite des Laufzeitintervalls**

> Zwei Sendezeiten lassen sich genau bei einem Abstand höchstens der Breite des Laufzeitintervalls exakt ausrichten.

*Lean:* `Research.AESM.PathSelfOrganization.synchronizable` · *Geltung:* Frei wählbare ganzzahlige Verzögerungen im geordneten Intervall. · *Annahmen:* — · *Ziele:* G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwischen geometrischer Möglichkeit und tatsächlicher Anpassung unterscheiden.

**KM-1300 · NEC · Gitter für gemeinsame Ankünfte**

> Unterschiedliche Reste der Sendezeiten modulo der Schrittweite verhindern Gleichzeitigkeit durch Verzögerungen aus diesem Gitter.

*Lean:* `Research.AESM.PathSelfOrganization.grid_obstruction` · *Geltung:* Beide Verzögerungen sind ganzzahlige Vielfache desselben Schritts. · *Annahmen:* — · *Ziele:* G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbleibende Zeitabweichungen auch innerhalb der Intervallbreite prüfen.

**KM-1301 · SUF · Vom zeitlichen Abstand zur Antwort**

> Eine Pause ab einer Zeitkonstante verhindert die Entladung, simultane Ankunft ermöglicht sie.

*Lean:* `Research.AESM.PathSelfOrganization.threshold_switch` · *Geltung:* Zwei isolierte Impulse mit Summe ab eins, einzeln höchstens 0,6, exponentielles Leck und positive Zeitkonstante. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein mögliches Wirkprinzip einer Laufzeitänderung prüfen.

**KM-1302 · LAW · Frühester Abbauzeitpunkt**

> Das Maximum aus Ende des Schutzes und Ende der Inaktivitätsfrist ist der erste zulässige Zeitpunkt.

*Lean:* `Research.AESM.MemoryProtection.first_eligible` · *Geltung:* Zwei feste Fristen, keine zwischenzeitliche Erneuerung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schutzfenster und letzte Nutzung getrennt festhalten.

**KM-1303 · SUF · Erhalt einer Kennung**

> Eine ursprünglich aktive Kennung bleibt bei beliebig vielen Erneuerungen erhalten, wenn sie nie entfernt wird.

*Lean:* `Research.AESM.MemoryProtection.survives` · *Geltung:* Feste Kontaktnamen und dokumentierte Übergänge. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den Schnitt der tatsächlich überlebenden Kontakte prüfen.

**KM-1304 · NEC · Platzbedarf geschützter Strukturen**

> Geschützte und neue Kontakte zusammen müssen in die verfügbare Kapazität passen.

*Lean:* `Research.AESM.MemoryProtection.protected_load` · *Geltung:* Schutz verhindert Entfernung, alle neuen Kennungen sind frisch. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Blockierten Neuerwerb bei langen Schutzfristen messen.

**KM-1305 · IMP · Erhaltene Aktivität ohne Spezifität**

> Bei unveränderter Antwort auf A kann eine zusätzliche Entladung bei B die A-Selektivität vollständig löschen.

*Lean:* `Research.AESM.MemoryProtection.lost_specificity` · *Geltung:* Ein einzelner Probeort und zwei Reize. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erhalt nur mit Vergleichsreiz beurteilen.

**KM-1306 · LAW · Zulässige Zeitkorrektur**

> Der Schritt in Richtung der beobachteten Postzeit bleibt im zulässigen Intervall und innerhalb der Schrittgrenze.

*Lean:* `Research.AESM.ConductionPlasticity.observed_step` · *Geltung:* Aktuelle Laufzeit zulässig und ganzzahlige Zeitstempel. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Einzelne genehmigte Änderungen im Laufzeitprotokoll prüfen.

**KM-1307 · SUF · Voraussetzung der festen Zeitreferenz**

> Bei passender Sendezeit und zulässiger Differenz zur Postzeit entspricht die Zeitkorrektur einem Schritt auf diese Differenz zu.

*Lean:* `Research.AESM.ConductionPlasticity.target_equivalence` · *Geltung:* Ankunft gehört zur aktuellen Verzögerung desselben Pakets, Zielzeit bezogen auf dessen Sendung. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Veraltete oder wechselnde Zeitbezüge vom Festzielmodell unterscheiden.

**KM-1308 · LAW · Gesamtbilanz mit Zellabbau**

> Anfangsbestand plus angenommener Zufluss ergibt den Endbestand zuzüglich Ausgaben und beim Abbau verworfener Restmittel.

*Lean:* `Research.AESM.ResourceDynamics.population_balance` · *Geltung:* Ganzzahlige Fensterbilanz, interne Transfers heben sich auf und neu angelegte Konten sind leer. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vorräte bei Geburt und Entfernung einschließlich Reservoirs summieren.

**KM-1309 · NEC · Doppelte Geburtsgrenze**

> Die Zahl der Geburten ist durch das Minimum aus lebenslangen Gründerplätzen und durch die finanzierbare Zahl begrenzt.

*Lean:* `Research.AESM.EnergeticStability.combined_birth_limit` · *Geltung:* Eindeutiger Platz je Geburt, positive Mindestkosten und vollständig gedeckte Kosten im betrachteten Konto. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine harte Gründergrenze von einer Ressourcenwirkung unterscheiden.

**KM-1310 · LAW · Ablauf eines Schutzfensters**

> Ohne Bestätigung endet der Schutz genau nach der anfänglichen Zahl geschützter Fenster.

*Lean:* `Research.AESM.MemoryProtection.countdown` · *Geltung:* Prüfung des alten Zählerstands, sättigender Abzug einer Einheit pro Fenster. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das erste wieder ungeschützte Fenster korrekt messen.

**KM-1311 · LAW · Restladung des einzelnen Startpfads**

> Nach mindestens 6000 µs verbleibt höchstens ein Viertel der anfänglichen Spannung als Multiplikationsfaktor.

*Lean:* `Research.AESM.PathSelfOrganization.parent_decay` · *Geltung:* Exponentielles Leck mit Zeitkonstante 4000 µs, exakte reelle Arithmetik. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ankunftsabstand und Elternsperre miteinander abgleichen.

**KM-1312 · SUF · Barriere vor der ersten Entladung**

> Für eine Schranke h unter eins genügen Startwert höchstens h und Restfaktorgrenze mal h plus Impulsgrenze höchstens h, um ein Überschreiten an allen Ankünften auszuschließen.

*Lean:* `Research.AESM.PathSelfOrganization.subthreshold_invariant` · *Geltung:* Nichtnegative Schranke h, Restfaktor nichtnegativ und beschränkt, Rekursion nur bis zur ersten Entladung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine mögliche Blockade der Entwicklung bereits vor der ersten wirksamen Paarung erkennen.

**KM-1313 · IMP · Unerreichbare erste Entladung**

> Aus Ruhe bleibt das Potential bei jeder Ankunft höchstens 8/15 und strikt unter eins.

*Lean:* `Research.AESM.PathSelfOrganization.silent_child` · *Geltung:* Bis zur ersten Entladung nur Impulse bis 0,4, Abstand mindestens 6000 µs und reines Leck mit Zeitkonstante 4000 µs. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1311, KM-1312 · *Status:* bewiesen

*NERVA:* Stille neuer Zellen bei nur einem Startkontakt vorhersagen.

**KM-1314 · LAW · Reichweite der Viertelschranke**

> Eine konstante nichtnegative Schranke h unter eins mit h/4 plus Impulsgrenze höchstens h existiert genau für Impulsgrenzen unter 3/4.

*Lean:* `Research.AESM.PathSelfOrganization.admissible_dose` · *Geltung:* Nichtnegative Obergrenze des Impulses und pauschaler Restfaktor bis ein Viertel. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Aus dem Versagen der Schranke bei 0,8 folgt keine Entladung.

**KM-1315 · LAW · Längerer Abstand zwischen Zustellungen**

> Nach mindestens 8000 µs beträgt der Restfaktor höchstens ein Sechstel.

*Lean:* `Research.AESM.PathSelfOrganization.long_gap_decay` · *Geltung:* Exponentielles Leck mit Zeitkonstante 4000 µs, reelle Rechnung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Aus den gemessenen Mindestabständen nachträglich eine engere Schranke ableiten.

**KM-1316 · IMP · Stille trotz stärkerer Anregung**

> Bei mindestens 8000 µs Abstand und Impulsen bis 0,8 bleibt die Spannung aus Ruhe an jeder Ankunft höchstens 24/25 und unter eins.

*Lean:* `Research.AESM.PathSelfOrganization.long_gap_child` · *Geltung:* Bis zur ersten Entladung additive Impulse und reines Leck mit Zeitkonstante 4000 µs. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1315, KM-1312 · *Status:* bewiesen

*NERVA:* Für die zweite Startstärke die Messannahmen getrennt prüfen.

**KM-1317 · LAW · Vier Zustände einer A-Kennung**

> Die Anzahlen weiterhin selektiver, mitaktiver, stiller und umgekehrt selektiver Zellen ergeben zusammen die Ausgangszahl.

*Lean:* `Research.Selectivity.ResponseHistory.partition` · *Geltung:* Zwei binäre Aktivitätsmengen auf denselben Kennungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Stille und Umkehr getrennt bilanzieren.

**KM-1318 · LAW · Durchgehende Selektivität**

> Eine Kennung überlebt die Messfolge genau bei Ausgangszugehörigkeit und Selektivität in allen Proben.

*Lean:* `Research.Selectivity.ResponseHistory.survivor_iff` · *Geltung:* Endliche Folge von Proben ohne Kennungswechsel. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage beschränkt sich auf die Messzeitpunkte.

**KM-1319 · LAW · Verknüpfung von Messfolgen**

> Für durchgehende Selektivität im zweiten Teil genügt die Übergabe der Überlebenden des ersten Teils als Anfangsmenge.

*Lean:* `Research.Selectivity.ResponseHistory.concatenate` · *Geltung:* Gleiche Bedeutung der Richtung über beide Teile. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Einen längeren Abrufversuch abschnittsweise auswerten.

**KM-1320 · LAW · Bilanz der ersten Abweichungen**

> Überlebende und die drei nach Art getrennten Erstverluste summieren sich zur Ausgangszahl.

*Lean:* `Research.Selectivity.ResponseHistory.first_loss_balance` · *Geltung:* Folge von Binärproben mit identischen Zellkennungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1317 · *Status:* bewiesen

*NERVA:* Erste Mitaktivierung gegenüber erstmaliger Stille und Umkehr abgrenzen.

**KM-1321 · LAW · Erholung derselben Zelle**

> Eine erholte Kennung ist am Ende selektiv und war bei mindestens einer früheren Probe unselektiv.

*Lean:* `Research.Selectivity.ResponseHistory.recovery_iff` · *Geltung:* Feste Ausgangsmenge und getrennte Endprobe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1318 · *Status:* bewiesen

*NERVA:* Ersatz durch andere Zellen ausschließen.

**KM-1322 · LAW · Zusammensetzung des Enderfolgs**

> Enderfolg ist die Summe aus unterbrechungsfreiem Erhalt und Erholung.

*Lean:* `Research.Selectivity.ResponseHistory.endpoint_balance` · *Geltung:* Identische Ausgangsmenge und Endprobe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Abruf und Erhalt im Verlauf unterscheiden.

**KM-1323 · IMP · Unbeobachtete Unterbrechung**

> Dieselbe Endselektivität ist auch nach vorübergehendem Ausfall möglich.

*Lean:* `Research.Selectivity.ResponseHistory.missed_interruption` · *Geltung:* Zwei Messfolgen mit gleichem Endpunkt. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zusätzliche Diagnosekopien während des zweiten Erwerbs vorsehen.

**KM-1324 · LAW · Verschiedene Erstverluste**

> Die Zahl der betroffenen Kennungen stimmt mit der Summe der Erstverluste einer Fehlerart überein.

*Lean:* `Research.Selectivity.ResponseHistory.no_double_count` · *Geltung:* Fehler betreffen nur noch nicht ausgeschiedene Zellen und schließen Fortbestand aus. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wiederholte Ereignisse derselben Zelle nicht mehrfach zählen.

**KM-1325 · LAW · Verlauf bei später robusten Zellen**

> Jede robuste A-Kennung gehört entweder zu den durchgehend erhaltenen oder zu den bis zum Ende von B erholten Zellen.

*Lean:* `Research.Selectivity.ResponseHistory.robust_split` · *Geltung:* Robustheit verlangt erneute Selektivität am Ende von B und in späteren Kontrollen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch robuste Kennungen auf zwischenzeitliche Ausfälle prüfen.

**KM-1326 · LAW · Lokale Schwellenreserven**

> Die gewünschte Antwort verträgt höchstens den Schwellenüberschuss als Abzug, die konkurrierende benötigt strikt mehr als ihren Überschuss.

*Lean:* `Research.Selectivity.LocalCompetition.margins` · *Geltung:* Reelle Potentiale mit inklusiver Auslöseschwelle. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleichheit an der Ablehnungsgrenze zählt als Aktivierung.

**KM-1327 · LAW · Hemmung in zwei Situationen**

> Ein gemeinsamer nichtnegativer Abzug trennt zwei Potentiale genau dann, wenn das erwünschte mindestens die Schwelle erreicht und strikt größer ist.

*Lean:* `Research.Selectivity.LocalCompetition.shared_inhibition` · *Geltung:* Ein fester Schwellenvergleich je Situation. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-1326 · *Status:* bewiesen

*NERVA:* Erforderliche Rangfolge vor einer Hemmung prüfen.

**KM-1328 · LAW · Erhalt und Neuerwerb bei gemeinsamer Hemmung**

> Ein gemeinsamer Abzug existiert genau dann, wenn die kleinere gewünschte Antwort die Schwelle erreicht und beide unerwünschten Antworten übertrifft.

*Lean:* `Research.Selectivity.LocalCompetition.retention_and_acquisition` · *Geltung:* Zwei Zellen, vier festgehaltene Potentiale und ein nichtnegativer Abzug. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1326 · *Status:* bewiesen

*NERVA:* Zellübergreifende Verträglichkeit der Schwellenreserven bestimmen.

**KM-1329 · IMP · Unvereinbare Hemmungsbereiche**

> Zwei einzeln trennbare Antwortpaare können einen gemeinsamen Hemmwert ausschließen.

*Lean:* `Research.Selectivity.LocalCompetition.separate_only` · *Geltung:* Konstruktives Beispiel bei Schwelle eins. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1328, KM-1327 · *Status:* bewiesen

*NERVA:* Lokale Unterschiede bei der Regulation berücksichtigen.

**KM-1330 · IMP · Grenze reiner Unterdrückung**

> Ein nichtnegativer Abzug erzeugt aus einer unterschwelligen Zielantwort keine selektive Entladung.

*Lean:* `Research.Selectivity.LocalCompetition.suppression_only` · *Geltung:* Additive Wirkung auf ein festgehaltenes Potential. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Neurekrutierung getrennt von Mitaktivierung prüfen.

**KM-1331 · IMP · Gemeinsame Obergrenze**

> Bei bereits aktiver Konkurrenz kann gleiches Abschneiden beider Potentiale keine Selektivität erzeugen.

*Lean:* `Research.Selectivity.LocalCompetition.uniform_ceiling` · *Geltung:* Einzelne Schwellenentscheidung mit festem Höchstwert. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Potentialdeckel und Austausch einzelner Kontakte unterscheiden.

**KM-1332 · LAW · Impuls nach Austausch**

> Ein neuer effektiver Impuls liegt zwischen null und dem Minimum aus 0,4 und alter effektiver Stärke.

*Lean:* `Research.Selectivity.ContactExchange.contact_cap` · *Geltung:* Erregender Eingang und exponentielle Dämpfung über nichtnegative Distanz. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die erste Zustellung von späteren Anpassungen trennen.

**KM-1333 · LAW · Nominelles Budget am Ziel**

> Ein einzelner Austausch erhält den Grad und erhöht weder die Summe der Impulsstärken noch deren Maximum.

*Lean:* `Research.Selectivity.ContactExchange.incident_bound` · *Geltung:* Unveränderte sonstige Kontakte und begrenzte Ersatzstärke. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1332 · *Status:* bewiesen

*NERVA:* Das Budget gilt für eine Zustellung je Kontakt.

**KM-1334 · SUF · Reserven beim Kontakttausch**

> Eine unveränderte Zielantwort bleibt selektiv, wenn das Gegenpotential selbst mit der zulässigen Höchststärke unter der Schwelle bleibt.

*Lean:* `Research.Selectivity.ContactExchange.idle_safety` · *Geltung:* Bisher stummer Beitrag und ein erregender Ersatzimpuls. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-1332 · *Status:* bewiesen

*NERVA:* Zusätzliche Mitaktivierung über die Restreserve eingrenzen.

**KM-1335 · IMP · Stummer Altpfad und aktiver Ersatz**

> Ein Ersatzimpuls von 0,4 kann bei gleicher maximaler Stärke ein Gegenpotential von 0,75 über die Schwelle eins heben.

*Lean:* `Research.Selectivity.ContactExchange.stale_counterexample` · *Geltung:* Bisheriger Kontakt liefert keinen Impuls. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleicher Eingangsgrad und Impulsdeckel gewährleisten keinen Erhalt.

**KM-1336 · LAW · Zulässige gemeinsame Anregung**

> Die zur Rekrutierung benötigte Stärke muss unterhalb der Mitaktivierungsgrenze und höchstens beim zulässigen Maximum liegen. Diese Bedingungen reichen aus.

*Lean:* `Research.Selectivity.ContactExchange.recruitment_window` · *Geltung:* Zwei lineare positive Wirkungen und zunächst unterschwellige neue Zielantwort. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Existenz einer verträglichen Stärke von ihrer lokalen Auswahl trennen.

**KM-1337 · SUF · Stabile Kontaktreihenfolge**

> Ein Abstand größer als das Doppelte der maximalen Störung bewahrt die Reihenfolge zweier Zeitfehler.

*Lean:* `Research.Selectivity.ContactExchange.timing_margin` · *Geltung:* Ganzzahlige Zeitfehler mit beidseitig beschränkter Änderung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitliche Quellwahl auf nahe Gleichstände untersuchen.

**KM-1338 · IMP · Wechsel des Zeitfavoriten**

> Eine verschobene Zielentladung kann die Rangfolge zweier unveränderter Quellzeiten vertauschen.

*Lean:* `Research.Selectivity.ContactExchange.ranking_reversal` · *Geltung:* Beispiel mit 1500 µs Zusatzlaufzeit. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitliche Rangfolge nur für das aktuelle Fenster interpretieren.

**KM-1339 · LAW · Reihenfolge fester Kontaktentscheidungen**

> Bei disjunkten festen Zugangs- und Abgangsmengen stimmen beide Reihenfolgen im Endbestand überein.

*Lean:* `Research.Selectivity.Interventions.order_irrelevant` · *Geltung:* Keine erneute Prüfung während der Operationen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zustandsabhängige Auswahl getrennt testen.

**KM-1340 · IMP · Vorübergehender Platzmangel**

> Ein zulässiger Tausch kann bei vorgezogener Bildung vorübergehend das Gradbudget überschreiten.

*Lean:* `Research.Selectivity.Interventions.no_free_slot` · *Geltung:* Ein Platz und zwei verschiedene Kennungen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Einzelne Schritte von gekoppeltem Austausch unterscheiden.

**KM-1341 · LAW · Bilanz des Strukturkontrasts**

> Der Effekt beider Schalter gegenüber der Referenz ist die Summe der beiden Einzelkontraste und ihrer Wechselwirkung.

*Lean:* `Research.Selectivity.Interventions.decomposition` · *Geltung:* Vier Messwerte auf derselben additiven Skala. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bildung und Abbau getrennt und gemeinsam untersuchen.

**KM-1342 · LAW · Prüfung der Additivität**

> Keine Wechselwirkung ist gleichbedeutend mit gleichem Abbaukontrast bei offener und geschlossener Bildung.

*Lean:* `Research.Selectivity.Interventions.no_interaction` · *Geltung:* Vier gemeinsam definierte Messwerte. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Additivität hängt von der jeweiligen Messskala ab.

**KM-1343 · IMP · Nicht identifizierte Wechselwirkung**

> Identische Ergebnisse für feste und vollständig veränderliche Struktur erlauben beide Vorzeichen der Wechselwirkung.

*Lean:* `Research.Selectivity.Interventions.same_endpoints` · *Geltung:* Vier Erfolgsanteile mit unbekannten Einzelarmen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die beiden Einzelarme sind für die Bestimmung nötig.

**KM-1344 · LAW · Zerlegung gepaarter Erhaltung**

> Der Unterschied am Endpunkt setzt sich exakt aus Unterschieden in fortlaufender Selektivität und Erholung zusammen.

*Lean:* `Research.Selectivity.Interventions.recovery_contrast` · *Geltung:* Beide Arme beginnen mit derselben Kennungsmenge. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1322 · *Status:* bewiesen

*NERVA:* Den A-Vorlauf vor dem Vergleich prüfen.

**KM-1345 · NEC · Signalnachweis durch Unterbrechung**

> Bei geänderter Ausgabe nach Entfernen eines Nachrichtenstroms muss dieser mindestens eine Nachricht enthalten haben.

*Lean:* `Research.Selectivity.Interventions.cut_witness` · *Geltung:* Identische deterministische Abbildung aller sonstigen Zustände und Nachrichten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Laufende Impulse in beiden Kopien gleich behandeln.

**KM-1346 · IMP · Aktivitätsänderung ohne Selektivität**

> Beide Aktivitätsmengen können sich nach einem Eingriff ändern und beide Selektivitätsmengen gleich bleiben.

*Lean:* `Research.Selectivity.Interventions.difference_without_selection` · *Geltung:* Explizite binäre Probe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Änderungen an Gründerzellen auf Richtungsspezifität prüfen.

**KM-1347 · IMP · Umbesetzung nach Eingriff**

> Bei unveränderter Anzahl selektiver Zellen können vor und nach dem Eingriff disjunkte Kennungen antworten.

*Lean:* `Research.Selectivity.Interventions.cut_ambiguity` · *Geltung:* Endliche binäre Antwortmengen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verluste und Zugewinne separat ausweisen.

**KM-1348 · NEC · Mindestzahl schwacher Beiträge**

> Bei höchstens 0,4 pro Beitrag erfordert eine Summe von mindestens eins wenigstens drei Beiträge.

*Lean:* `Research.Selectivity.WeakInputs.three_required` · *Geltung:* Vollständige additive Bilanz aus Ruhe. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehrere Beiträge können von derselben Quelle stammen.

**KM-1349 · SUF · Hinreichendes Dreierfenster**

> Drei Beiträge von je mindestens 0,36 erreichen bei höchstens 400 µs Spreizung die Schwelle eins.

*Lean:* `Research.Selectivity.WeakInputs.sufficient` · *Geltung:* Exponentieller Abfall mit 4000 µs Zeitkonstante ohne Reset und ohne Gegensignal. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei ersten Entladungen die tatsächlichen Zustellzeiten und Amplituden prüfen.

**KM-1350 · SUF · Räumliche Bedingung für drei Gründer**

> Drei Impulse mit Gewicht 0,4 genügen bei Entfernungen bis 0,5 und Spreizung bis 400 µs.

*Lean:* `Research.Selectivity.WeakInputs.spatial_triplet` · *Geltung:* Dämpfungslänge fünf und Membranzeit 4000 µs im reduzierten Summenmodell. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1349 · *Status:* bewiesen

*NERVA:* Räumliche Nähe zusammen mit Laufzeiten erfassen.

**KM-1351 · IMP · Gleiche Impulszahl bei ungleicher Wirkung**

> Drei Impulse der Stärke 0,4 erreichen gemeinsam die Schwelle, nach Vorziehen der ersten beiden um 4000 µs jedoch nicht.

*Lean:* `Research.Selectivity.WeakInputs.synchronous_only` · *Geltung:* Exponentieller Abfall aus Ruhe. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleiche Quellanzahl sichert keine Auslösung.

**KM-1352 · IMP · Redundante Gründer**

> Bei vier gleichzeitigen Impulsen zu je 0,4 bleibt die Schwelle nach beliebigem Einzelausfall erreicht.

*Lean:* `Research.Selectivity.WeakInputs.no_individual_necessity` · *Geltung:* Additive Beiträge und Schwelle eins. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein erfolgloser Einzeleingriff schließt einen gemeinsamen Beitrag nicht aus.

**KM-1353 · LAW · Erhalt in zwei Übertragungsproben**

> Gemeinsamer Erhalt ist mindestens die Summe beider Einzelerfolge abzüglich der Ausgangsgröße und höchstens der kleinere Einzelerfolg.

*Lean:* `Research.Selectivity.Transfer.transfer_bounds` · *Geltung:* Gleiche Ausgangskennungen in beiden Proben. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gezoomte und verschobene Aufnahmen anhand identischer Zellen auswerten.

**KM-1354 · IMP · Verschiedene Übertragungsträger**

> Beide Bildvarianten können jeweils Erfolge zeigen und keine gemeinsame selektive Kennung besitzen.

*Lean:* `Research.Selectivity.Transfer.separate_success` · *Geltung:* Zwei Proben mit getrennter Belegung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gemeinsamen Transfer über Schnittmengen prüfen.

**KM-1355 · LAW · Reproduzierte Eingänge**

> Bei gleichem Zustand und gleicher Eingabe liefert eine feste Abbildung dieselbe Ausgabe.

*Lean:* `Research.Selectivity.Transfer.repeated_input` · *Geltung:* Vollständiger Anfangszustand einschließlich Zufall und wartender Impulse. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Frische Aufnahme und neuer Reizinhalt getrennt dokumentieren.

**KM-1356 · LAW · Schwächung je aktivem Kontakt**

> Bei festem nichtnegativem Beitrag wächst der durch eins plus Kontaktzahl dividierte Wert mit zunehmender Last nie.

*Lean:* `Research.Selectivity.ContactExchange.load_antitone` · *Geltung:* Anzahl unterschiedlicher positiver Eingangskontakte im Messfenster, sonst gleiche Bedingungen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lokale Dosis und mögliche Folgeaktivität getrennt prüfen.

**KM-1357 · LAW · Vergleich mit konstantem Viertel**

> Der abgeschwächte Beitrag beträgt genau ab drei Kontakten höchstens ein Viertel der Ausgangsstärke.

*Lean:* `Research.Selectivity.ContactExchange.fixed_four` · *Geltung:* Positiver Beitrag und ganzzahlige Kontaktzahl. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lokale Schwächung mit fester Dosis bei gleichem Ausgangsimpuls vergleichen.

**KM-1358 · LAW · Schwächung und Restreserve**

> Die Gegenantwort bleibt genau dann unterschwellig, wenn die Ausgangsstärke kleiner als die mit eins plus Kontaktzahl multiplizierte Restreserve ist.

*Lean:* `Research.Selectivity.ContactExchange.protected_margin` · *Geltung:* Ein zusätzlicher Impuls bei festem Hintergrundpotential. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schwellenreserven und lokale Last getrennt messen.

**KM-1359 · IMP · Endliche Last ohne Schutzgarantie**

> Zu jeder endlichen Kontaktzahl gibt es ein zuvor unterschwelliges Potential, das ein abgeschwächter Beitrag aus 0,4 aktiviert.

*Lean:* `Research.Selectivity.ContactExchange.finite_load_counterexample` · *Geltung:* Inklusive Schwelle eins und reelle Potentiale. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1356 · *Status:* bewiesen

*NERVA:* Ohne garantierte Mindestreserve kann jede positive Dosis Mitaktivierung auslösen.

**KM-1360 · LAW · Vorrang bestehender Positionen**

> Bei Erweiterung bleiben alle bisherigen Zellen an ihren Positionen erhalten.

*Lean:* `Research.Regulation.Stationarity.old_sites` · *Geltung:* Vereinigung der Kennungen mit Vorrang der gespeicherten Orte. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wachstum ohne Verschiebung ausdrücken.

**KM-1361 · LAW · Anfangsort einer neuen Zelle**

> Eine vorgeschlagene bisher freie Kennung erhält den angegebenen Ort und wird Teil des Graphen.

*Lean:* `Research.Regulation.Stationarity.fresh_site` · *Geltung:* Nur neue Kennungen werden erstmalig platziert. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Ortswahl bei Geburt von späterer Bewegung unterscheiden.

**KM-1362 · SUF · Bestandsschutz beim Zellzuwachs**

> Alle alten Kontakte behalten beide Endpunkte und erfüllen weiterhin die Gültigkeitsbedingungen.

*Lean:* `Research.Regulation.Stationarity.valid_extension` · *Geltung:* Gültiger Ausgangsgraph und reine Erweiterung der Zellmenge. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1360 · *Status:* bewiesen

*NERVA:* Dauerhafte Zellkennungen und interne Speicheradressen unterscheiden.

**KM-1363 · LAW · Länge erhaltener Verbindungen**

> Die Länge eines bestehenden Kontakts bleibt bei festen Endpunkten und stationären Zellpositionen konstant.

*Lean:* `Research.Regulation.Stationarity.fixed_length` · *Geltung:* Kontakt und Endpunkte in beiden gültigen Graphen aktiv. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Änderungen von Leitung und Gewicht sind weiterhin möglich.

**KM-1364 · LAW · Stationarität über eine Entwicklung**

> Bei lokaler Ortstreue über jeden Schritt behält eine durchgehend lebende Zelle den Anfangsort.

*Lean:* `Research.Regulation.Stationarity.permanent_site` · *Geltung:* Die Kennung bleibt an jedem Zwischenzeitpunkt vorhanden. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch Zwischenfenster prüfen.

**KM-1365 · SUF · Kontaktumbau bei festen Positionen**

> Jede zulässige Zugangsmenge lässt sich zusammen mit einem Abbau ohne Ortsänderung in einen gültigen Graphen überführen.

*Lean:* `Research.Regulation.Stationarity.renewal_without_motion` · *Geltung:* Gültige Kontaktenden und positive Laufzeiten, ohne zusätzliche Finanzierungsprüfung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Topologische Freiheit von räumlicher Bewegung trennen.

**KM-1366 · LAW · Leitungsplastizität ohne Bewegung**

> Jede positive neue Laufzeitbelegung erhält die betrachtete Graphgültigkeit und Stationarität.

*Lean:* `Research.Regulation.Stationarity.delay_freedom` · *Geltung:* Endpunkte und Koordinaten unverändert. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Separat prüfen, welche Laufzeiten die lokale Regel erzeugt.

**KM-1367 · IMP · Lücke in der Positionsgeschichte**

> Eine gelöschte und wiederverwendete Kennung kann trotz schrittweiser Ortstreue an einem anderen Ort auftauchen.

*Lean:* `Research.Regulation.Stationarity.recycled_identity` · *Geltung:* Zwei verschiedene Standorte und ein Zwischenzustand ohne die Kennung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eindeutige dauerhafte Kennungen oder Generationen benötigen.

**KM-1368 · LAW · Vollständig bezahlter Umbau**

> Eine positive Zusatzforderung ist genau dann ausführbar, wenn Grundbedarf plus Zusatzkosten in Speicher und verfügbaren Zufluss samt Bestand passen.

*Lean:* `Research.Regulation.LocalAccounts.approved_iff` · *Geltung:* Natürliche Quanten mit gekappter Zufuhr und vorrangigem Grundbedarf. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ablehnung und unbeglichene Pflichtkosten getrennt erfassen.

**KM-1369 · LAW · Vollständige örtliche Bilanz**

> Rest, tatsächlich gedeckter Grundbedarf, zugelassener Umbau und Überlauf ergeben den bisherigen Bestand samt Zufuhr. Der Rest bleibt beschränkt.

*Lean:* `Research.Regulation.LocalAccounts.local_balance` · *Geltung:* Überschreitende optionale Kosten werden vollständig abgelehnt. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ereignisse und Restguthaben fensterweise prüfen.

**KM-1370 · LAW · Startguthaben bei Geburt**

> Bei vorab gedeckter Geburt geht das Guthaben der neuen Zelle ohne Verdoppelung in die gemeinsame Bilanz ein.

*Lean:* `Research.Regulation.LocalAccounts.funded_birth` · *Geltung:* Das Gründerkonto bezahlt Gebühr und Startguthaben vollständig. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1369 · *Status:* bewiesen

*NERVA:* Der Sonderfall eines leeren neuen Kontos setzt den Übertrag gleich null.

**KM-1371 · LAW · Platz und Finanzierung**

> Zulässiger Zuwachs erfordert und erlaubt gleichzeitig freie Plätze nach Abbau und vollständige Deckung aus der gekappten Zufuhr.

*Lean:* `Research.Regulation.LocalAccounts.simultaneous_budget` · *Geltung:* Positive Zahl frischer Kontakte zu gleichem positivem Einzelpreis. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1368 · *Status:* bewiesen

*NERVA:* Kapazität, Geld und Kandidatenangebot getrennt ausweisen.

**KM-1372 · IMP · Doppelt vergebenes Guthaben**

> Zwei einzeln bezahlbare Ereignisse können dasselbe Restguthaben überbeanspruchen.

*Lean:* `Research.Regulation.LocalAccounts.stale_approval` · *Geltung:* Zwei Anfragen zu je zwei bei Bestand drei. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lokale Konten nach jeder Zahlung fortschreiben.

**KM-1373 · LAW · Fehlender Jaccard-Nenner**

> Der Überlappungsquotient ist genau bei zwei leeren Antwortmengen undefiniert.

*Lean:* `Research.Regulation.PatternSeparation.absent` · *Geltung:* Endliche binäre Beobachtungen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Undefinierten Quotienten und erfolglose Aktivitätsbedingung auseinanderhalten.

**KM-1374 · LAW · Zerlegung der Antwortmengen**

> Die Vereinigung zählt gemeinsame und exklusive Zellen je einmal. Die Einzelzählungen enthalten die gemeinsamen Zellen zweimal.

*Lean:* `Research.Regulation.PatternSeparation.union_split` · *Geltung:* Dieselben beobachtbaren Zellkennungen in beiden Proben. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Rohzählungen neben der normierten Trennung führen.

**KM-1375 · LAW · Exakter Trennwert**

> Sind beide Antworten aktiv, entspricht eins minus Überlappung dem Anteil exklusiver Antworten an der Vereinigung.

*Lean:* `Research.Regulation.PatternSeparation.ratio` · *Geltung:* Beide Aktivitätsmengen nicht leer. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1374 · *Status:* bewiesen

*NERVA:* Die Raten aus ganzzahligen Zählungen rekonstruieren.

**KM-1376 · LAW · Normierte Trennung mit Ausfällen**

> Der wirksame Trennwert jeder Probe liegt zwischen null und eins.

*Lean:* `Research.Regulation.PatternSeparation.unit_interval` · *Geltung:* Eine oder zwei fehlende Antworten erhalten den Wert null. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1375 · *Status:* bewiesen

*NERVA:* Fehlschläge im Nenner der Hauptauswertung behalten.

**KM-1377 · LAW · Vollständige Trennung**

> Der wirksame Trennwert ist genau bei zwei nichtleeren disjunkten Antwortmengen eins.

*Lean:* `Research.Regulation.PatternSeparation.perfect` · *Geltung:* Binär gemessene Aktivität auf identischen Zellen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1375 · *Status:* bewiesen

*NERVA:* Eine leere Antwort verhindert Erfolg.

**KM-1378 · IMP · Scheinbare Trennung durch Stille**

> Eine einseitig stumme Probe kann den rohen Trennwert eins und den wirksamen Wert null haben.

*Lean:* `Research.Regulation.PatternSeparation.one_sided` · *Geltung:* Ein reagierendes Einzelneuron und eine leere Menge. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unbedingte Quote und Aktivitätsausfälle berichten.

**KM-1379 · LAW · Exakte Schwellenprüfung**

> Ein rationaler Mindestwert lässt sich ohne Rundung durch zwei Produkte natürlicher Zahlen prüfen.

*Lean:* `Research.Regulation.PatternSeparation.threshold_test` · *Geltung:* Positive Vergleichsnenner und zwei aktive Antworten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1375 · *Status:* bewiesen

*NERVA:* Grenzfälle bei numerisch gerundeten Tabellen prüfen.

**KM-1380 · LAW · Gewinn an Trennung**

> Der wirksame Trennwert steigt genau dann, wenn die gemeinsame Zahl relativ zur Vereinigung sinkt.

*Lean:* `Research.Regulation.PatternSeparation.gain_iff` · *Geltung:* Beide Reizrichtungen in beiden Bedingungen aktiv. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vergleiche bei veränderter Rekrutierung durch Kreuzprodukte prüfen.

**KM-1381 · LAW · Gewinn bei gleicher Aktivität**

> Bei gleicher Summe der beiden Einzelzählungen steigt die Trennung genau bei kleinerer Schnittmenge.

*Lean:* `Research.Regulation.PatternSeparation.fixed_mass` · *Geltung:* Beidseitig aktive Bedingungen und übereinstimmende Aktivitätssumme. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1380, KM-1374 · *Status:* bewiesen

*NERVA:* Ein Vergleich bei gleicher Masse ist strenger als gleiche Netzgröße.

**KM-1382 · NEC · Trennungsgrenze durch Rekrutierung**

> Die wirksame Trennung ist höchstens zwei minus der Summe der Einzelzählungen geteilt durch die beobachtbare Zellzahl.

*Lean:* `Research.Regulation.PatternSeparation.density_ceiling` · *Geltung:* Beide Antworten aktiv, Vereinigung innerhalb des untersuchten Pools. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1375, KM-1374 · *Status:* bewiesen

*NERVA:* Direkt angeregte Zellen aus der Kapazität herausrechnen.

**KM-1383 · IMP · Hoher Wert ohne B-spezifische Zelle**

> Trotz zweier aktiver Richtungen und eines Trennwerts von 0,9 kann die B-exklusive Menge leer bleiben.

*Lean:* `Research.Regulation.PatternSeparation.asymmetric_performance` · *Geltung:* Zehn aktive Zellen in A und eine davon in B. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* KM-1375 · *Status:* bewiesen

*NERVA:* Richtungsspezifischen Erwerb zusätzlich messen.

**KM-1384 · LAW · Originalkennungen als Bitmasken**

> Bitweise Zählung liefert exakt die Schnitt-, Vereinigungs- und Exklusivgrößen der dekodierten Antwortmengen.

*Lean:* `Research.Regulation.MaskReadout.decoded_counts` · *Geltung:* Gemeinsame Nummerierung von null bis n−1. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1374 · *Status:* bewiesen

*NERVA:* Rohmasken der Versuche ohne Neuordnung prüfen.

**KM-1385 · LAW · Übereinstimmung der Auslese**

> Der aus den Masken berechnete rationale Wert entspricht einschließlich der Aktivitätsprüfung der Mengendefinition.

*Lean:* `Research.Regulation.MaskReadout.decoded_score` · *Geltung:* Begrenzte Kennungsbreite und unveränderte Bitpositionen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1384, KM-1375 · *Status:* bewiesen

*NERVA:* Die ausführbare Lean-Prüfung mit der Satzformulierung verbinden.

**KM-1386 · NEC · Beobachtbare Population**

> Vereinigungsgröße und Zahl ausgeschlossener Anschlüsse sind zusammen höchstens die Gesamtzellzahl.

*Lean:* `Research.Regulation.MaskReadout.excluded_ports` · *Geltung:* Bitweise kein gemeinsamer Treffer mit den Eingangsanschlüssen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1384 · *Status:* bewiesen

*NERVA:* Bei fester Anschlusszahl ändert sich der beobachtbare Anteil mit N.

**KM-1387 · LAW · Exakte Wirkung reiner Unterdrückung**

> Trennung wächst genau dann, wenn der Verlust gemeinsamer Antworten mal früherer Vereinigung den Verlust der Vereinigung mal früherer Schnittmenge übersteigt.

*Lean:* `Research.Regulation.Inhibition.thinning_rule` · *Geltung:* Beide Seiten bleiben aktiv und beide Mengen können nur schrumpfen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1380 · *Status:* bewiesen

*NERVA:* Erst die Teilmengenbedingung prüfen, dann die Differenzen auswerten.

**KM-1388 · IMP · Ausfall nur exklusiver Antworten**

> Sinkende Aktivität bei gleich großer Schnittmenge kann den wirksamen Trennwert nicht erhöhen.

*Lean:* `Research.Regulation.Inhibition.exclusive_loss` · *Geltung:* Beide Ausgangsantworten aktiv, spätere Mengen jeweils Teilmengen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1387 · *Status:* bewiesen

*NERVA:* Stärkere Hemmung braucht eine differentielle Wirkung.

**KM-1389 · SUF · Selektive Unterdrückung gemeinsamer Antworten**

> Bei bereits exklusiven Antworten genügt ein positiver Verlust gemeinsamer Kennungen, der mindestens dem Verlust der Vereinigung entspricht.

*Lean:* `Research.Regulation.Inhibition.shared_loss` · *Geltung:* Reine Unterdrückung und beidseitige Aktivität in beiden Vergleichen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1387 · *Status:* bewiesen

*NERVA:* Den Anteil tatsächlich passender Messpaare ausweisen.

**KM-1390 · LAW · Verträglichkeit heterogener Hemmung**

> Ein gemeinsamer nichtnegativer Antrieb existiert genau bei nichtnegativer kleinster normierter Zielreserve oberhalb beider normierter Gegenreserven.

*Lean:* `Research.Regulation.Inhibition.common_drive` · *Geltung:* Zwei feste Potentialpaare und zwei positive lokale Empfindlichkeiten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zellunterschiede können das gemeinsame Hemmungsfenster verschieben.

**KM-1391 · IMP · Nichtmonotone Trennung unter Hemmung**

> Bei drei Zellen kann ein mittlerer Hemmungswert besser trennen als sowohl schwächere als auch stärkere Hemmung.

*Lean:* `Research.Regulation.Inhibition.intermediate_peak` · *Geltung:* Zwei starke bevorzugte und eine schwächere gemeinsame Antwort. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1380, KM-1377 · *Status:* bewiesen

*NERVA:* Stille bei starker Unterdrückung verhindert einen globalen Monotonieschluss.

**KM-1392 · NEC · Exklusive Kapazität für Paare**

> Zwei gerichtete Exklusivantworten je robustem Paar müssen in der Auslassungsprobe vorhanden sein.

*Lean:* `Research.Regulation.Identity.stable_capacity` · *Geltung:* Paarzahl ist das Minimum der beiden robusten Kennungszahlen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Richtungsüberzahl liefert keine zusätzlichen Paare.

**KM-1393 · NEC · Aktivitätsbedingung für robusten Erwerb**

> Ein robustes Paar erzwingt beidseitige Aktivität und positive wirksame Trennung bei Auslassung.

*Lean:* `Research.Regulation.Identity.robust_activity` · *Geltung:* Dieselben Kennungen über die vorgesehenen Lern- und Prüfzeitpunkte. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1392, KM-1375 · *Status:* bewiesen

*NERVA:* Die Umkehrung benötigt Kenntnisse über Vorgeschichte und Identität.

**KM-1394 · NEC · Trennungsuntergrenze bei Erhalt**

> Bei gemeinsamem robustem Erfolg ist der Trennwert mindestens die doppelte Paarzahl geteilt durch die Vereinigungsgröße.

*Lean:* `Research.Regulation.Identity.robust_floor` · *Geltung:* Prüfung mit ausgelassenen Eingängen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1393 · *Status:* bewiesen

*NERVA:* Strukturelle Schranken von Erfolgsquoten unterscheiden.

**KM-1395 · IMP · Perfekte Trennung ohne Neuerwerb**

> Ein vollständig trennender, unveränderter Aktivitätscode kann null neu erworbene Paare haben.

*Lean:* `Research.Regulation.Identity.no_acquisition` · *Geltung:* Identische Antworten bereits vor der Erfahrung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1377 · *Status:* bewiesen

*NERVA:* Vergleich vor dem ersten Lernfenster verlangen.

**KM-1396 · IMP · Austausch der Antwortträger**

> Trotz anfänglicher Stille, beider Neuerwerbe und perfekter Trennung an zwei Endpunkten kann jedes robuste Paar fehlen.

*Lean:* `Research.Regulation.Identity.silent_baseline_not_enough` · *Geltung:* Die Selektivität geht auf andere Zellen über. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1377 · *Status:* bewiesen

*NERVA:* Identitäten unter Ruhe und Störung verfolgen.

**KM-1397 · LAW · Korrektur für frühe Erstverluste**

> Die robuste A-Zahl ist höchstens die robuste durchgehend erhaltene Zahl plus alle Erstverluste während der Zusatzproben.

*Lean:* `Research.Regulation.Identity.loss_budget` · *Geltung:* Drei disjunkte Arten der ersten Abweichung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwischenzeitliche Verluste erfordern tatsächliche Zwischenproben.

**KM-1398 · LAW · Überlappende Eingangspulse**

> Bei zwei Mengen mit je 32 Anschlüssen und k gemeinsamen Stellen gibt es 64−k verschiedene und 64−2k exklusive Eingänge.

*Lean:* `Research.Regulation.Sequence.input_overlap` · *Geltung:* Gleiche Nummerierung und zwei Einzelpulse. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1374 · *Status:* bewiesen

*NERVA:* Die Eingangsüberlappung misst noch keine zeitliche Trennung.

**KM-1399 · IMP · Gleiche Reize in beiden Reihenfolgen**

> Bei identischen Reizen kann die Vertauschung in einer festen Abbildung keine wirksame Trennung erzeugen.

*Lean:* `Research.Regulation.Sequence.identical_drives` · *Geltung:* Gleiche vollständige Startzustände und deterministischer Ablauf. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1375 · *Status:* bewiesen

*NERVA:* Vollständige Eingangsüberlappung als technische Kontrolle prüfen.

**KM-1400 · NEC · Sättigungsgrenze bei neun Zehnteln**

> Bei mindestens 90 Prozent Rekrutierung je Richtung bleibt die Trennung höchstens ein Fünftel.

*Lean:* `Research.Regulation.Sequence.saturation_limit` · *Geltung:* Beide Richtungen im selben endlichen Pool aktiv. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1382 · *Status:* bewiesen

*NERVA:* Eine einzelne gesättigte Richtung reicht für diese Schranke nicht aus.

**KM-1401 · NEC · Voraussetzung für die dritte Erfahrung**

> Der Erfolg nach C setzt das zuvor erworbene und robust erhaltene A/B-Paar voraus.

*Lean:* `Research.Regulation.Sequence.triple_requires_joint` · *Geltung:* A und B müssen mit ihren robusten Kennungen bestehen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Pause und Störung bleiben Teil der Definition.

**KM-1402 · IMP · Drei Kontraste mit zwei Kennungen**

> C kann neu auf den C/D-Kontrast reagieren und dieselbe Zelle wie die erhaltene A-Antwort verwenden.

*Lean:* `Research.Regulation.Sequence.reused_third` · *Geltung:* Neuerwerb von C bezieht sich nur auf die C/D-Vorprobe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zusätzlich disjunkte C-Kennungen ausweisen.

**KM-1403 · NEC · Kapazität für drei Antwortträger**

> Ein gemeinsamer Erfolg mit mindestens einer separaten C-Kennung verlangt drei verschiedene Kennungen.

*Lean:* `Research.Regulation.Sequence.distinct_third` · *Geltung:* Selektivität von A und B an derselben Nachprobe und zusätzliche C-Kennung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine geteilte Repräsentation bleibt außerhalb der strengeren Zählung.

**KM-1404 · LAW · Aktivitätsquote und mittlere Trennung**

> Die mittlere wirksame Trennung ist der Anteil beidseitig aktiver Fälle mal deren bedingtem Mittel.

*Lean:* `Research.Regulation.Study.valid_fraction` · *Geltung:* Mindestens ein beidseitig aktives Paar. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Änderungen der Aktivitätsquote und der Trennung getrennt untersuchen.

**KM-1405 · NEC · Obergrenze durch beidseitige Aktivität**

> Das unbedingte Mittel ist höchstens der Anteil beidseitig aktiver Paare.

*Lean:* `Research.Regulation.Study.activity_ceiling` · *Geltung:* Einheitliche Gewichtung der Sitzungen, positive Versuchszahl in der Interpretation. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1376 · *Status:* bewiesen

*NERVA:* Stumme Fälle begrenzen den Gesamterfolg.

**KM-1406 · IMP · Rangumkehr bei Ausschluss von Stille**

> Ein Vergleich nur aktiver Proben kann die Reihenfolge der unbedingten Mittel umkehren.

*Lean:* `Research.Regulation.Study.conditional_reversal` · *Geltung:* Zwei Versuche je Arm mit und ohne beidseitige Antwort. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Keine nachträgliche Auswahl aktiver Testläufe.

**KM-1407 · LAW · Zusatzgewinn über den Vorlauf**

> Größerer Vorher-Nachher-Gewinn ist gleichbedeutend mit einer Zunahme des Abstands zur Kontrolle.

*Lean:* `Research.Regulation.Study.gain_beyond_baseline` · *Geltung:* Zwei Zeitpunkte auf gemeinsamer additiver Skala. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bestehende Trennung und Zugewinn getrennt berichten.

**KM-1408 · LAW · Gemeinsamer Zeitmaßstab**

> Gleiche positive Skalierung von Zeitabstand und Zeitkonstante lässt das zweite Potential gleich.

*Lean:* `Research.Regulation.TemporalStability.common_clock` · *Geltung:* Zwei Impulse und reine exponentielle Leckage. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Absolute Leitungszeiten nicht unbesehen mit skalieren.

**KM-1409 · LAW · Selektives Zeitintervall**

> Ein früherer Impulsabstand löst aus und ein späterer nicht genau dann, wenn die Integrationsgrenze im halboffenen Intervall der Abstände liegt.

*Lean:* `Research.Regulation.TemporalStability.discriminative_band` · *Geltung:* Positiver erster Impuls, zweiter unterschwellig und positive Zeitkonstante. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die inklusive Auslöseschwelle entscheidet den Randfall.

**KM-1410 · LAW · Variable Leckage über mehrere Intervalle**

> Der Rest ist der Startwert mal der Exponentialfunktion der negativen Summe aller Zeitverhältnisse.

*Lean:* `Research.Regulation.TemporalStability.accumulated_leak` · *Geltung:* Reine Leckage ohne Strom und Rücksetzung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitskalen durch integrierte Abklingwirkung vergleichen.

**KM-1411 · SUF · Gedämpfte Rückwirkung**

> Bei einheitlicher Kontraktionsschranke für Leckfaktor und Rückwirkung klingt der Unterschied zwischen Vergleichszuständen ab.

*Lean:* `Research.Regulation.TemporalStability.feedback_decay` · *Geltung:* Nichtnegative Differenzfolge mit linearer oberer Vergleichsdynamik. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die reale Schwellendynamik müsste die Schranke gesondert erfüllen.

**KM-1412 · SUF · Dauerhafte Störreserve**

> Bei Faktor q zwischen null und eins und additiver Störung bis δ bleibt die Schranke δ geteilt durch eins minus q erhalten.

*Lean:* `Research.Regulation.TemporalStability.input_tube` · *Geltung:* Ausgang bereits innerhalb der Schranke und q strikt unter eins. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lokale Störung und Rückkopplung gemeinsam begrenzen.

**KM-1413 · IMP · Sprung an der Auslöseschwelle**

> Beliebig nahe Potentiale können verschiedene binäre Spikeentscheidungen liefern.

*Lean:* `Research.Regulation.TemporalStability.small_voltage_large_spike` · *Geltung:* Inklusive feste Schwelle eins. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Potentialstabilität schützt ohne Reserve keinen binären Antwortcode.

**KM-1414 · LAW · Umnummerierung der Antworten**

> Eine injektive Umbenennung der Kennungen erhält die wirksame Trennung.

*Lean:* `Research.Regulation.RelayFiltering.relabeling` · *Geltung:* Identische injektive Abbildung für beide Reizrichtungen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zellnamen und beobachtete Struktur unterscheiden.

**KM-1415 · IMP · Verlust durch Zusammenlegung**

> Eine nichtinjektive Projektion kann perfekte Trennung auf null senken.

*Lean:* `Research.Regulation.RelayFiltering.merged_sources` · *Geltung:* Zwei verschiedene Quellen enden an derselben Kennung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-1377, KM-1375 · *Status:* bewiesen

*NERVA:* Rohauflösung und tatsächlich beobachtbare Kanäle getrennt prüfen.

**KM-1416 · IMP · Zeitlose Aggregation**

> Die Vereinigung zweier Aktivitätsmengen als alleinige Eingabe kann die Reihenfolge nicht bewahren.

*Lean:* `Research.Regulation.RelayFiltering.order_loss` · *Geltung:* Die gesamte spätere Antwort hängt nur von der Vereinigung ab. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitinformationen vor ihrer Verdichtung prüfen.

**KM-1417 · IMP · Bleibende Kollision bei Rückwirkung**

> Identische projizierte Folgen führen auch bei rekurrenter Verarbeitung aus gleichem Zustand zum gleichen Endzustand.

*Lean:* `Research.Regulation.RelayFiltering.feedback_collision` · *Geltung:* Gleiche deterministische Aktualisierung einschließlich Spuren und Verzögerungen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine rückwirkende Schaltung kann verlorene Eingänge nur mit zusätzlicher Information trennen.

**KM-1418 · IMP · Scheinbare Trennung durch Startzustand**

> Ein rein zustandsabhängiger Beobachter kann bei identischer Eingabe maximal verschiedene Antworten erzeugen.

*Lean:* `Research.Regulation.RelayFiltering.context_confound` · *Geltung:* Verschiedene Startzustände und konstante Abhängigkeit vom Reiz. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G13 Selektive Aufmerksamkeit · *Hängt ab von:* KM-1377 · *Status:* bewiesen

*NERVA:* Vor jeder kontrastierten Probe den vollständigen Ausgangszustand kopieren.

**KM-1419 · LAW · Reife bei lokaler Bestätigung**

> Der begrenzte Reifezähler ist der kleinere Wert aus Kappe und Anfangsstand plus aufsummierter Bestätigung.

*Lean:* `Research.Regulation.Maturation.cumulative` · *Geltung:* Natürliche nichtnegative Evidenz ohne Rückgang. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die gemessene Wartezeit von einer kontinuierlichen Reifeentwicklung trennen.

**KM-1420 · LAW · Freigabebedingung eines lokalen Zählers**

> Reife verlangt und erlaubt ausreichende Obergrenze und kumulierte Bestätigung.

*Lean:* `Research.Regulation.Maturation.mature_iff` · *Geltung:* Lokaler additiver Zähler mit Sättigung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1419 · *Status:* bewiesen

*NERVA:* Eine reine Altersgrenze wäre ein anderes Modell.

**KM-1421 · LAW · Dauerhafter Reifezuwachs**

> Der begrenzte Bestätigungszähler kann ohne Vergessen nicht zurückgehen.

*Lean:* `Research.Regulation.Maturation.no_regression` · *Geltung:* Jeder Zuwachs ist nichtnegativ und die Obergrenze konstant. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1419 · *Status:* bewiesen

*NERVA:* Degradation und Abbau benötigen eigene Regeln.

**KM-1422 · IMP · Verschiedene Reife bei gleichem Alter**

> Ein lokaler Zähler kann bei gleicher Beobachtungsdauer null bleiben oder die Sättigung erreichen.

*Lean:* `Research.Regulation.Maturation.same_age_different_stage` · *Geltung:* Unterschiedliche Bestätigungsfolgen und positiver Horizont. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Alter und beanspruchungsabhängige Entwicklung getrennt beobachten.

**KM-1423 · SUF · Zeitlich begrenzter Reifeschutz**

> Bei Bestätigung bis zur Schwelle schützt eine daraus abgeleitete Sperrdauer mindestens ebenso viele Fenster.

*Lean:* `Research.Regulation.Maturation.protection_window` · *Geltung:* Die Dauer wird beim Beginn auf den lokalen Zählerstand festgelegt. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1420 · *Status:* bewiesen

*NERVA:* Eine Kante kann nach Ende dieser Frist wieder abbaubar sein.

**KM-1424 · LAW · Serielle Signalwege**

> Kosten und Leitungszeiten addieren sich bei Verkettung.

*Lean:* `Research.Regulation.PathEconomy.serial` · *Geltung:* Geordnete Kontaktlisten und einheitlicher Bilanzhorizont. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehrfach durchlaufene Kontakte mehrfach zählen.

**KM-1425 · LAW · Zerlegung der Pfadkosten**

> Die Summe der Einzelkosten entspricht der Wartungssumme plus gewichteter Lastsumme und gewichteter Längensumme.

*Lean:* `Research.Regulation.PathEconomy.totals` · *Geltung:* Einheitliche Umrechnung der drei Größen auf dieselbe Kosteneinheit. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der lineare Ansatz ist eine externe Modellannahme.

**KM-1426 · NEC · Mindestkosten und Mindestdauer**

> Die Dauer ist mindestens die Kontaktzahl an Zeiteinheiten. Kosten sind mindestens die Kontaktzahl mal Untergrenze je Kante.

*Lean:* `Research.Regulation.PathEconomy.path_limit` · *Geltung:* Positive ganzzahlige Laufzeiten und einheitliche Preisuntergrenze. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zusätzliche Integrationszeit bleibt unberücksichtigt.

**KM-1427 · IMP · Langer Einzelkontakt mit geringeren Kosten**

> Ein geometrisch längerer Einzelkontakt kann bei gleicher Gesamtstrecke billiger und dennoch langsamer als ein zweistufiger Weg sein.

*Lean:* `Research.Regulation.PathEconomy.longer_but_cheaper` · *Geltung:* Konkrete additive Kosten und frei gewählte positive Laufzeiten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Geometrie, Kosten und Latenz getrennt vergleichen.

**KM-1428 · LAW · Kosten je erfolgreicher Sitzung**

> Bei fester positiver Erfolgszahl verteuern positive Ausgaben erfolgloser Versuche den Quotienten. Bei null Erfolgen bleibt er undefiniert.

*Lean:* `Research.Regulation.PathEconomy.failed_trials_cost` · *Geltung:* Ganzzahlige verbrauchte Ressourcen über alle Sitzungen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kosten und Zähler einschließlich Fehlschlägen berichten.

**KM-1429 · LAW · Bedingte regionale Größenreferenz**

> Im Potenzmodell ändert eine Vervielfachung um k die zweite Größe um den Faktor k hoch α.

*Lean:* `Research.Regulation.PathEconomy.scale_ratio` · *Geltung:* Positive Ausgangsgröße, positiver Faktor und positive Konstante. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Keine regionale Proportion wird als Lernziel vorgeschrieben.

**KM-1430 · LAW · Machbarkeit gerundeter Referenzen**

> Die aufgerundete zweite Masse passt genau bei ausreichender erster Masse im Budget und reeller zweiter Größe innerhalb des Rests.

*Lean:* `Research.Regulation.PathEconomy.fits_budget` · *Geltung:* Diskretes Gesamtbudget und Aufrundung auf natürliche Zahlen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein erfülltes Budget garantiert keine Leistungsfähigkeit.

**KM-1431 · IMP · Unterbestimmter Skalierungsexponent**

> Bei positiver Konstante stimmen Exponenten eins und zwei am Eingang eins überein und unterscheiden sich bei zwei.

*Lean:* `Research.Regulation.PathEconomy.single_point` · *Geltung:* Zwei Potenzmodelle und ein gemeinsamer Referenzpunkt. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Einzelmessung bestimmt kein Skalierungsgesetz.

**KM-1432 · LAW · Eindeutiger Träger**

> Exklusivität verlangt eine Antwort nur auf den eigenen Reiz.

*Lean:* `Research.Ladder.Exclusivity.exclusive_iff` · *Geltung:* Endliche Rivalenmenge. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Masken aufteilen.

**KM-1433 · LAW · Getrennte Träger**

> Verschiedene Motive haben disjunkte exklusive Träger.

*Lean:* `Research.Ladder.Exclusivity.rivals` · *Geltung:* Gemeinsame Vergleichsmenge. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Doppelzählung ausschließen.

**KM-1434 · LAW · Weitere Konkurrenten**

> Zusätzliche Konkurrenten können Exklusivität nur beschneiden.

*Lean:* `Research.Ladder.Exclusivity.add_rivals` · *Geltung:* Feste Antworten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Prüfumfang fixieren.

**KM-1435 · LAW · Strengerer Erwerb**

> Mehr Konkurrenten vergrößern den Neuerwerb nicht.

*Lean:* `Research.Ladder.Exclusivity.harder_gain` · *Geltung:* Identische Antwortdaten vor und nach dem Block. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vergleichsmenge fixieren.

**KM-1436 · LAW · Robuster Zugang**

> Neue Träger sind in beiden Darstellungen exklusiv und vorher bei beiden abwesend.

*Lean:* `Research.Ladder.Exclusivity.gain_iff` · *Geltung:* Derselbe Zielreiz. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erwerb operationalisieren.

**KM-1437 · IMP · Keine Änderung**

> Unveränderte Antworten lassen keinen neuen Träger zu.

*Lean:* `Research.Ladder.Exclusivity.unchanged` · *Geltung:* Beide Proben identisch zur Vorstufe. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vorherwert beachten.

**KM-1438 · IMP · Getrennte Kennungen**

> Gleich große Antwortmengen können disjunkt sein.

*Lean:* `Research.Ladder.Exclusivity.no_common_witness` · *Geltung:* Endliches Beispiel. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Träger vergleichen.

**KM-1439 · IMP · Wiederverwendung**

> Ein Neuerwerb kann einen früher bei anderen Reizen aktiven Träger nutzen.

*Lean:* `Research.Ladder.Exclusivity.reuse` · *Geltung:* Reizspezifischer Ausschluss. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Strenge Vorgeschichte getrennt prüfen.

**KM-1440 · LAW · Gemeinsamer Merkmalsraum**

> Die Summe exklusiver Träger ist durch das Merkmalsbudget beschränkt.

*Lean:* `Research.Ladder.Exclusivity.feature_budget` · *Geltung:* Gleiche Auslese und disjunkte Zuweisung. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kapazität begrenzen.

**KM-1441 · NEC · Mindestzahl an Merkmalen**

> Je m Träger für k Motive erfordern mindestens k mal m Merkmale.

*Lean:* `Research.Ladder.Exclusivity.simultaneous_limit` · *Geltung:* Gleichzeitig exklusive Antworten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nutzbarkeit separat prüfen.

**KM-1442 · LAW · Lückenloser Erhalt**

> Jeder verbleibende Träger bestand alle geforderten Proben.

*Lean:* `Research.Ladder.Retention.follow_iff` · *Geltung:* Endliche Prüfliste. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kennungen fortschreiben.

**KM-1443 · LAW · Verlängerter Horizont**

> Zusätzliche Proben können den erhaltenen Bestand nur verkleinern.

*Lean:* `Research.Ladder.Retention.extension` · *Geltung:* Identische Vorgeschichte. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verlust von Erholung trennen.

**KM-1444 · LAW · Nächster Schnitt**

> Eine weitere Probe schneidet den Bestand mit ihrer Trägermenge.

*Lean:* `Research.Ladder.Retention.next_probe` · *Geltung:* Fortgesetzte Prüfung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Replay validieren.

**KM-1445 · LAW · Verlustbilanz**

> Der bisherige Bestand zerfällt in erhaltene und verlorene Kennungen.

*Lean:* `Research.Ladder.Retention.loss_balance` · *Geltung:* Feste Merkmalskennungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verlust quantifizieren.

**KM-1446 · IMP · Verdeckte Unterbrechung**

> Ausgelassene Proben können zwischenzeitlichen Verlust verbergen.

*Lean:* `Research.Ladder.Retention.interrupted` · *Geltung:* Endliches Gegenbeispiel. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Prüfdichte angeben.

**KM-1447 · NEC · Erfolgreiche Vorstufe**

> Ein später Erfolg erfordert bestandene Vorstufen.

*Lean:* `Research.Ladder.Retention.earlier_level` · *Geltung:* Geschachtelte Anforderungen und schrumpfende alte Mengen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schwierigkeit ordnen.

**KM-1448 · SUF · Gleicher Anfang**

> Identische Präfixe ergeben identische Zwischenzustände.

*Lean:* `Research.Ladder.Retention.crossed_prefix` · *Geltung:* Gleicher Start und deterministische Aktualisierung. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontrollarme paaren.

**KM-1449 · IMP · Späteres Vergessen**

> Jeder endliche Erfolg ist mit späterem Vergessen vereinbar.

*Lean:* `Research.Ladder.Retention.finite_horizon` · *Geltung:* Unbeschränkte Fortsetzung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Dauer begrenzen.

**KM-1450 · LAW · Zeitkennung**

> Zeitfach und Zellnummer sind aus dem Schlüssel eindeutig bestimmbar.

*Lean:* `Research.Ladder.Timing.key_injective` · *Geltung:* Zellnummer unter der Breite. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Masken vergleichen.

**KM-1451 · IMP · Zeitliche Trennung**

> Eine einzelne Zelle kann in zwei Zeitfächern trennen.

*Lean:* `Research.Ladder.Timing.one_cell_two_bins` · *Geltung:* Diskrete Fächer. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zellen und Zeit getrennt zählen.

**KM-1452 · IMP · Zeitversatz**

> Ein stabiler Zellträger kann bei Zeitverschiebung ausfallen.

*Lean:* `Research.Ladder.Timing.timing_jitter` · *Geltung:* Exakter Zeitabgleich. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Robustheit pro Code prüfen.

**KM-1453 · IMP · Neues Zeitfach**

> Ein neues Zeitmerkmal erfordert keine neu reagierende Zelle.

*Lean:* `Research.Ladder.Timing.temporal_novelty` · *Geltung:* Gleiche Zellnummer. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erwerb begrenzen.

**KM-1454 · LAW · Paarbilanz**

> Mehr Erfolge entsprechen einem Überschuss einseitiger Siege.

*Lean:* `Research.Ladder.Controls.paired_gain` · *Geltung:* Gemeinsame Sitzungskennungen. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontrollen paaren.

**KM-1455 · LAW · Gemeinsame Siege**

> Der Überschuss gegenüber der Summe beider Kontrollen begrenzt alleinige Siege nach unten.

*Lean:* `Research.Ladder.Controls.common_wins` · *Geltung:* Gepaarte Fälle. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gemeinsame Erfolge prüfen.

**KM-1456 · IMP · Getrennte Vorteile**

> Zwei Einzelvorteile garantieren keinen gemeinsamen Sieg.

*Lean:* `Research.Ladder.Controls.separate_advantages` · *Geltung:* Zwei gepaarte Fälle. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gemeinsame Kontrolle einfordern.

**KM-1457 · IMP · Hohe Einzelraten**

> Vier Einzelraten von je drei Vierteln erlauben null gemeinsame Erfolge.

*Lean:* `Research.Ladder.Controls.marginal_trap` · *Geltung:* Vier Sitzungen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schnitt je Sitzung zählen.

**KM-1458 · IMP · Austausch der Träger**

> Zwei bestandene Prüfungen garantieren keine gemeinsame Kennung.

*Lean:* `Research.Ladder.Controls.displaced_carrier` · *Geltung:* Vier Motive. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Träger verfolgen.

**KM-1459 · NEC · Unterschiedliche Erfahrungen**

> Verschiedene Ausgaben verlangen verschiedene Folgen und Endzustände.

*Lean:* `Research.Ladder.Controls.exposure_witness` · *Geltung:* Gleiche feste Funktionen und Startzustände. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ursachen eingrenzen.

**KM-1460 · IMP · Flüchtiger Unterschied**

> Ein festes Speicherregister erlaubt kurzzeitig verschiedene Ausgaben.

*Lean:* `Research.Ladder.Controls.transient_only` · *Geltung:* Zustand mit flüchtiger Komponente. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Speicherwirkung getrennt testen.

**KM-1461 · LAW · Strengere Vorgeschichte**

> Mehr ausgeschlossene Kennungen vergrößern den Erwerb nicht.

*Lean:* `Research.Ladder.Controls.stricter_history` · *Geltung:* Feste Endantwort. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vorgeschichte auswerten.

**KM-1462 · LAW · Zwei korrekte Schritte**

> Bei korrektem Zwischenwert ist die Zielprüfung die Prüfung des zweiten Schritts am Sollwert.

*Lean:* `Research.Ladder.Composition.correct_chain` · *Geltung:* Deterministische Verkettung. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwischenantwort erfassen.

**KM-1463 · SUF · Rückschluss vom Ziel**

> Korrektes Ende erzwingt korrekten Zwischenwert bei treuer zweiter Stufe und injektivem Soll.

*Lean:* `Research.Ladder.Composition.faithful_second` · *Geltung:* Keine Umgehung. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Voraussetzungen prüfen.

**KM-1464 · LAW · Vertauschte Zwischenwerte**

> Gegenläufige Permutationen lassen alle Endwerte unverändert.

*Lean:* `Research.Ladder.Composition.relabeling` · *Geltung:* Zwei verkettete Funktionen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwischenstufe intervenieren.

**KM-1465 · IMP · Doppelfehler**

> Zwei durchgehend falsche Teilantworten können jedes Endziel erreichen.

*Lean:* `Research.Ladder.Composition.double_error` · *Geltung:* Zweifache Negation bei identischem Soll. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Enderfolg begrenzen.

**KM-1466 · LAW · Gleiche Kantensumme**

> Die Summe der Ausgangsgrade zählt dieselben Kontakte wie die Summe der Eingangsgrade.

*Lean:* `Research.LinkStudy.Degree.incidence` · *Geltung:* Gerichtete Vorgängermengen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gradbilanzen prüfen.

**KM-1467 · NEC · Lokale Gradgrenze**

> Bei N Zellen hat jedes Ziel höchstens N−1 Eingänge.

*Lean:* `Research.LinkStudy.Degree.local_cap` · *Geltung:* Keine Schleifen oder mehrfachen Vorgänger. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unzulässige Grade erkennen.

**KM-1468 · NEC · Gesamtgrenze**

> Einfache gerichtete Graphen tragen höchstens N(N−1) Kontakte.

*Lean:* `Research.LinkStudy.Degree.global_cap` · *Geltung:* Keine Selbstkontakte. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1467 · *Status:* bewiesen

*NERVA:* Kontaktbudgets begrenzen.

**KM-1469 · LAW · Regelmäßiger Eingangsgrad**

> Der einheitliche Eingangsgrad k erzeugt Nk Kontakte.

*Lean:* `Research.LinkStudy.Degree.regular_count` · *Geltung:* Jedes Ziel besitzt denselben Grad. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Aufwand berechnen.

**KM-1470 · SUF · Realisierbare Grade**

> Jede Liste zulässiger Eingangsgrade lässt sich gleichzeitig verwirklichen.

*Lean:* `Research.LinkStudy.Degree.realize` · *Geltung:* Vorgänger frei wählbar, kein Ausgangslimit. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Strukturelle Voraussetzungen prüfen.

**KM-1471 · LAW · Verteilbarkeit des Budgets**

> E Kontakte mit höchstens zwei benachbarten Eingangsgraden sind genau bis N(N−1) realisierbar.

*Lean:* `Research.LinkStudy.Degree.balanced_iff` · *Geltung:* N positiv, einfache gerichtete Kontakte, freie Partnerwahl. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1468, KM-1470 · *Status:* bewiesen

*NERVA:* Feste Budgets konstruieren.

**KM-1472 · LAW · Zahl höherer Grade**

> E modulo N ist die Anzahl der Ziele über dem abgerundeten Mittelgrad.

*Lean:* `Research.LinkStudy.Degree.upper_count` · *Geltung:* Ausgeglichene Gradesetzung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Rundung dokumentieren.

**KM-1473 · LAW · Fester Aufwand**

> Die gerichtete Kantendichte sinkt streng mit der Zellzahl.

*Lean:* `Research.LinkStudy.Degree.budget_dilution` · *Geltung:* Positives Kontaktbudget, mehr als eine Zelle. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Skalierung vergleichen.

**KM-1474 · LAW · Belegungsanteil**

> Bei k Eingängen beträgt der belegte Anteil k/(N−1).

*Lean:* `Research.LinkStudy.Degree.regular_density` · *Geltung:* Reguläres Design für N größer eins. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Grad und Anteil unterscheiden.

**KM-1475 · IMP · Ungleiche Ausgänge**

> Ein Eingang pro Zelle erlaubt zwischen null und drei Ausgängen.

*Lean:* `Research.LinkStudy.Degree.degree_not_outdegree` · *Geltung:* Vier Zellen ohne Schleifen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Fanout separat messen.

**KM-1476 · LAW · Stichprobe ohne Zurücklegen**

> Genau j markierte Partner werden durch getrennte Auswahl aus markierten und übrigen Partnern gezählt.

*Lean:* `Research.LinkStudy.Sampling.exact_count` · *Geltung:* Endliche Menge, j höchstens Stichprobengröße. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Aktive Kontakte zählen.

**KM-1477 · LAW · Fehlender Zugriff**

> Die Zahl der Stichproben ohne markierten Partner ist der Binomialkoeffizient des unmarkierten Vorrats.

*Lean:* `Research.LinkStudy.Sampling.none_selected` · *Geltung:* Einmalige Wahl verschiedener Partner. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1476 · *Status:* bewiesen

*NERVA:* Kontaktlose Ziele prüfen.

**KM-1478 · LAW · Mittlerer Zugriff**

> Über alle k-Teilmengen enthält jede Position denselben Anteil an Inzidenzen.

*Lean:* `Research.LinkStudy.Sampling.first_moment` · *Geltung:* Vorgegebene markierte Teilmenge. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erwartungswert begründen.

**KM-1479 · LAW · Schwellenzählung**

> Die Zahl der Stichproben oberhalb einer Mindestquote ist die Summe der zulässigen Trefferhäufigkeiten.

*Lean:* `Research.LinkStudy.Sampling.threshold_count` · *Geltung:* Einheitliche Stichprobengröße. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1476 · *Status:* bewiesen

*NERVA:* Anteil möglicher Verdrahtungen bestimmen.

**KM-1480 · LAW · Exakter Nenner**

> Die ausführbare Rechnung liefert die Zahl ausreichender und aller möglichen Stichproben.

*Lean:* `Research.LinkStudy.Counts.ratio_meaning` · *Geltung:* Zulässige Stichprobengröße und feste Markierung. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1479 · *Status:* bewiesen

*NERVA:* Parameter ohne Rundungsverlust prüfen.

**KM-1481 · LAW · Erwartete aktive Eingänge**

> Ein Ziel außerhalb m aktiver Zellen erhält im Mittel mk/(N−1) aktive Eingänge.

*Lean:* `Research.LinkStudy.Density.direct_mean` · *Geltung:* Gleichgewichtete k-Teilmengen aller anderen Zellen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1478 · *Status:* bewiesen

*NERVA:* Kontakt und Spike trennen.

**KM-1482 · LAW · Mitwachsende Reize**

> Der mittlere Zugriff beträgt k/16 plus k/(16(N−1)).

*Lean:* `Research.LinkStudy.Density.fixed_degree` · *Geltung:* Aktive Masse N/16, fester Grad im Modell. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Größenvergleich bedingen.

**KM-1483 · LAW · Fallender Mittelwert**

> Bei positivem konstantem Grad und N/16 aktiven Quellen sinkt der erwartete Zugriff mit N.

*Lean:* `Research.LinkStudy.Density.larger_pool` · *Geltung:* Ziel selbst inaktiv, gleichförmige Wahl. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1482 · *Status:* bewiesen

*NERVA:* Grenzrichtung prüfen.

**KM-1484 · LAW · Konstanter Kantenanteil**

> Beim Anteil p beträgt der modellierte Zugriff Np/16.

*Lean:* `Research.LinkStudy.Density.fixed_share` · *Geltung:* Aktive Masse N/16, mittlerer Grad p(N−1). · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Größenabhängigkeit trennen.

**KM-1485 · LAW · Konstante Kontaktzahl**

> Bei E Kontakten beträgt der modellierte Zugriff E/(16(N−1)).

*Lean:* `Research.LinkStudy.Density.fixed_budget` · *Geltung:* Aktive Masse N/16, betrachtete Ziele mit Mittelgrad E/N. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zielgruppe kennzeichnen.

**KM-1486 · SUF · Zielgruppenmittel**

> Der Mittelgrad einer Zielgruppe reicht zur Berechnung ihrer erwarteten Trefferzahl im linearen Modell.

*Lean:* `Research.LinkStudy.Density.subset_mean` · *Geltung:* Gleiche markierte Quellmasse für alle Ziele. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Teilgruppen getrennt prüfen.

**KM-1487 · IMP · Abweichender Teilgrad**

> Selbst zwei benachbarte Grade garantieren kein repräsentatives Zielgruppenmittel.

*Lean:* `Research.LinkStudy.Density.target_bias` · *Geltung:* Vier Ziele. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Tatsächliche Gradverteilung ausweisen.

**KM-1488 · IMP · Mittelwert ohne Schwelleninformation**

> Gleiche Summen über zwei Ziele erlauben verschiedene Zahlen von Schwellenüberschreitungen.

*Lean:* `Research.LinkStudy.Density.mean_not_threshold` · *Geltung:* Ganzzahlige Kontakte, Schwelle zwei. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verteilung messen.

**KM-1489 · NEC · Begrenzte Beiträge**

> Das Erreichen einer Schwelle verlangt eine entsprechend große Summe maximaler Einzelbeiträge und Restspannung.

*Lean:* `Research.LinkStudy.Coincidence.limited` · *Geltung:* Nichtnegative Impulsalter, exponentieller Zerfall. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Aktivierungen begrenzen.

**KM-1490 · LAW · Sicheres Erreichen**

> Die Summe der minimalen Amplituden bei maximalem Alter entscheidet über sicheres Erreichen am Prüfzeitpunkt.

*Lean:* `Research.LinkStudy.Coincidence.robust_iff` · *Geltung:* Fester Rest, linearer Zerfall, Extremfall gemeinsam zulässig. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitstreuung mit Kosten vergleichen.

**KM-1491 · NEC · Mindestzahl anfänglicher Beiträge**

> Bei höchstens 0,065 pro Beitrag sind mindestens 16 Impulse für Schwelle eins nötig.

*Lean:* `Research.LinkStudy.Coincidence.initial_floor` · *Geltung:* Aus Ruhe ohne weiteren Antrieb. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1489 · *Status:* bewiesen

*NERVA:* Vor dem Lernen prüfen.

**KM-1492 · NEC · Grenze nach Gewichtsänderung**

> Bei höchstens 0,82 je Beitrag braucht Schwelle eins mindestens zwei Impulse.

*Lean:* `Research.LinkStudy.Coincidence.learned_floor` · *Geltung:* Aus Ruhe ohne weiteren Antrieb. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1489 · *Status:* bewiesen

*NERVA:* Zugang zur Aktivierung prüfen.

**KM-1493 · IMP · Verlust durch Alterung**

> Sechzehn identische Beiträge erreichen gemeinsam Schwelle eins und nach einer Zeitkonstante verfehlen sie diese.

*Lean:* `Research.LinkStudy.Coincidence.dispersed` · *Geltung:* Lineares Modell am festen Auslesezeitpunkt. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Spitzen und verfügbare Ladung unterscheiden.

**KM-1494 · IMP · Restspannung**

> Ein Impuls von 0,82 kann mit 0,2 Restspannung Schwelle eins überschreiten.

*Lean:* `Research.LinkStudy.Coincidence.residual_matters` · *Geltung:* Linearer Summationsfall. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ruheannahme prüfen.

**KM-1495 · NEC · Versorgte Folgewelle**

> Jede Folgewelle benötigt mindestens so viele Eingänge wie Zielzahl mal Mindestanschlüsse.

*Lean:* `Research.LinkStudy.Waves.one_wave` · *Geltung:* Beschränkte Ausgänge der Quellen, einmalige Inzidenzen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vorgängerbeitrag prüfen.

**KM-1496 · NEC · Tiefe der Wellen**

> Die aktive Masse nach h Schritten mal q hoch h ist höchstens die Anfangsmasse mal b hoch h.

*Lean:* `Research.LinkStudy.Waves.chain` · *Geltung:* Je Ziel mindestens q aktive Vorgänger der Vorwelle und je Quelle höchstens b Folgekontakte. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1495 · *Status:* bewiesen

*NERVA:* Kettenbreite begrenzen.

**KM-1497 · SUF · Leere Folgewelle**

> Unterschreitet das gesamte fortgesetzte Budget den Bedarf eines Ziels, bleibt die Welle leer.

*Lean:* `Research.LinkStudy.Waves.extinction` · *Geltung:* Gleiche Vorwellenannahmen auf jedem Schritt. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1496 · *Status:* bewiesen

*NERVA:* Aktivierung ohne Zusatzquellen prüfen.

**KM-1498 · IMP · Gleicher Grad und anderer Weg**

> Eingangsgrad und Ausgangsgrad eins an allen Zellen bestimmen die Erreichbarkeit nach zwei Schritten nicht.

*Lean:* `Research.LinkStudy.Waves.routing` · *Geltung:* Zwei Graphen auf vier Zellen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Topologie als Einflussgröße festhalten.

**KM-1499 · LAW · Maximaler privater Verlust**

> Gezielte Auslassung trifft so viele private Stellen wie mit ihrem Budget möglich.

*Lean:* `Research.LinkStudy.Overlap.attained` · *Geltung:* Endliche Reizmenge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schlechtesten Fall konstruieren.

**KM-1500 · LAW · Garantierte private Quote**

> Eine positive Quote m bleibt sicher, wenn und nur wenn Überlappung plus Auslassungsbudget plus m in die Reizgröße passt.

*Lean:* `Research.LinkStudy.Overlap.guarantee_iff` · *Geltung:* Beliebige Auslassungen bis zum Budget. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-1499 · *Status:* bewiesen

*NERVA:* Trennbedingungen definieren.

**KM-1501 · LAW · Sechzehn Stellen**

> Vier private Stellen sind bei vier möglichen Auslassungen genau bis acht gemeinsamen Stellen garantiert.

*Lean:* `Research.LinkStudy.Overlap.sixteen` · *Geltung:* Festes Motiv mit sechzehn Stellen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-1500 · *Status:* bewiesen

*NERVA:* Überlappungsreihe einordnen.

**KM-1502 · LAW · Verbleibende Privatmenge**

> Eine Mindestzahl privater Stellen lässt sich durch markierte Stichproben der verbleibenden Reizmenge zählen.

*Lean:* `Research.LinkStudy.Overlap.retained_count` · *Geltung:* Gleich große Restmengen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-1479 · *Status:* bewiesen

*NERVA:* Gleichverteilung getrennt voraussetzen.

**KM-1503 · LAW · Strikte Dominanz**

> Eine einzige aktive Stelle außerhalb des Rivalen genügt genau zur strikten Dominanz.

*Lean:* `Research.LinkStudy.Overlap.strict_iff` · *Geltung:* Alle aktiven Stellen gehören zum Ziel. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Absolute Quote getrennt prüfen.

**KM-1504 · LAW · Mindestquote und Dominanz**

> Die robuste ideale Entscheidung verlangt ausreichend Gesamtstellen und mindestens eine verbleibende Stelle außerhalb des Rivalen.

*Lean:* `Research.LinkStudy.Overlap.ideal_gate` · *Geltung:* Antwort genau gleich überlebenden Zielstellen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-1500, KM-1503 · *Status:* bewiesen

*NERVA:* Grenze des idealen Vergleichs bestimmen.

**KM-1505 · IMP · Paarweise Trennung**

> Strikte Dominanz gegenüber jedem Rivalen erfordert keine gemeinsam exklusive Kennung.

*Lean:* `Research.LinkStudy.Overlap.no_common_private` · *Geltung:* Kleine Gruppen mit verschiedenen Überlappungen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Private Stellen gegen die Vereinigung prüfen.

**KM-1506 · IMP · Gleiche Zielüberlappung**

> Dieselben Zielüberschneidungen mit drei Rivalen lassen auch zwei private Stellen zu.

*Lean:* `Research.LinkStudy.Overlap.same_pairwise` · *Geltung:* Alternatives kleines Beispiel. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Geometrie der Rivalen beachten.

**KM-1507 · LAW · Gemeinsamer Kern**

> Ein gemeinsamer disjunkter Kern ändert bei fester Antwort die Rangfolge nicht.

*Lean:* `Research.LinkStudy.Shared.invariant_rank` · *Geltung:* Gleiche Gewichtung aller Treffer. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Trainings- und Ausleseeffekt unterscheiden.

**KM-1508 · LAW · Kern und Quote**

> Die aktive Kernmenge reduziert die nötige private Aktivität für die Gesamtquote.

*Lean:* `Research.LinkStudy.Shared.quota` · *Geltung:* Getrennter Kern und Privatteil. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erfolgskriterium zerlegen.

**KM-1509 · NEC · Identische Mengen**

> Vollständig überlappende gleich große Mengen erzwingen gleiche deterministische Antworten.

*Lean:* `Research.LinkStudy.Shared.full_overlap` · *Geltung:* Derselbe Zustand und keine Zusatzinformation. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unterscheidbarkeit begrenzen.

**KM-1510 · LAW · Erhalt der Gesamtdosis**

> Die Dosis nach Weglassen gemeinsamer Stellen bleibt genau bei proportionaler Amplitudenerhöhung gleich.

*Lean:* `Research.LinkStudy.Shared.compensated_iff` · *Geltung:* Gleiche positive Restzahl von Eingängen, lineare Summe. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontrolle dimensionieren.

**KM-1511 · IMP · Vollständiges Entfernen**

> Nach Entfernen aller Eingänge kann keine endliche Einzelstärke eine positive Gesamtdosis erhalten.

*Lean:* `Research.LinkStudy.Shared.no_compensation` · *Geltung:* Positive Ausgangsdosis. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nicht verfügbare Kontrolle ausweisen.

**KM-1512 · IMP · Gleiche Ladung**

> Gleich große positive Gesamtdosen erlauben null oder eine aktive Zelle.

*Lean:* `Research.LinkStudy.Shared.equal_charge` · *Geltung:* Zwei Zielzellen mit Einzelschwelle eins. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ladung und Aktivität getrennt messen.

**KM-1513 · LAW · Variable Schrittfehler**

> Der Betrag des Gesamtfehlers ist höchstens die Summe der einzelnen Fehlergrenzen einschließlich Startfehler.

*Lean:* `Research.LinkStudy.Timing.cumulative` · *Geltung:* Additive Laufzeit eines bestimmten Weges. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitliche Reichweite berechnen.

**KM-1514 · LAW · Scharfe Fensterbreite**

> Der Startradius plus h mal Schrittfehler ist der kleinste sicher deckende Radius.

*Lean:* `Research.LinkStudy.Timing.covers_iff` · *Geltung:* Alle gleichgerichteten Extremwerte sind zulässig. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verdeckung durch enge Fenster prüfen.

**KM-1515 · LAW · Verwechslungsfreie Fenster**

> Zwei geschlossene Zeitfenster sind genau bei Abstand größer als der Summe ihrer Radien getrennt.

*Lean:* `Research.LinkStudy.Timing.separated_iff` · *Geltung:* Geordnete Zentren, nichtnegative Radien. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Randfälle festlegen.

**KM-1516 · LAW · Benachbarte Übergänge**

> Beim Abstand D sind die sicheren Fenster genau für 2b+(2h+1)j kleiner als D getrennt.

*Lean:* `Research.LinkStudy.Timing.adjacent` · *Geltung:* Startfehler b und gleicher Schrittfehler j. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1515 · *Status:* bewiesen

*NERVA:* Kettentiefe und Streuung vergleichen.

**KM-1517 · IMP · Verdeckte Zeitabweichung**

> Eine späte Zwischenantwort kann bei der nächsten Antwort exakt ausgeglichen werden.

*Lean:* `Research.LinkStudy.Timing.cancellation` · *Geltung:* Gegenläufige Schrittfehler. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwischenzeiten prüfen.

**KM-1518 · LAW · Breiteres Zeitfenster**

> Bei unveränderten Ereignissen kann die erfasste Zellmenge nur wachsen.

*Lean:* `Research.LinkStudy.Readout.widening` · *Geltung:* Gleiches Zentrum. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Neue Aktivität von Ausleseeffekten trennen.

**KM-1519 · SUF · Getrennte Ereignisse**

> Nicht überlappende Fenster können kein Ereignis gemeinsam enthalten.

*Lean:* `Research.LinkStudy.Readout.no_double_event` · *Geltung:* Geschlossene Intervalle. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1515 · *Status:* bewiesen

*NERVA:* Zeitzuordnung prüfen.

**KM-1520 · IMP · Wiederkehrende Zelle**

> Getrennte Ereignisse können dieselbe Zellkennung tragen.

*Lean:* `Research.LinkStudy.Readout.event_vs_cell` · *Geltung:* Zwei Spikes in getrennten Fenstern. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Identitäten gesondert vergleichen.

**KM-1521 · LAW · Erhalt strikter Dominanz**

> Die zusätzlichen Rivalentreffer müssen unter altem Vorsprung plus neuen Zieltreffern bleiben.

*Lean:* `Research.LinkStudy.Readout.survival` · *Geltung:* Ursprüngliche Quote erreicht, Antwortmenge erweitert. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verlust der Dominanz erklären.

**KM-1522 · IMP · Neue Gleichstände**

> Breitere Fenster können einen bisherigen Erfolg zerstören.

*Lean:* `Research.LinkStudy.Readout.lost_in_wide` · *Geltung:* Fester Spikezug und zwei Alternativen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Änderungsrichtung getrennt messen.

**KM-1523 · IMP · Neue Treffer**

> Breitere Fenster können die nötige Zielquote erstmals erfüllen.

*Lean:* `Research.LinkStudy.Readout.regained_in_wide` · *Geltung:* Fester Spikezug und zwei Alternativen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gegenrichtung erfassen.

**KM-1524 · LAW · Dreistufige Verkettung**

> Korrekte Antworten an allen Übergängen entsprechen korrekten Teilfunktionen auf den Sollvorgängern.

*Lean:* `Research.LinkStudy.Composition.three_links` · *Geltung:* Deterministische Vermittlung ohne Umgehung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwischenwerte separat prüfen.

**KM-1525 · NEC · Endfehler**

> Ein falscher Endwert verlangt mindestens einen Fehler auf dem vorgesehenen Weg.

*Lean:* `Research.LinkStudy.Composition.wrong_endpoint` · *Geltung:* Drei reine Funktionsschritte. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1524 · *Status:* bewiesen

*NERVA:* Teilfehler suchen.

**KM-1526 · LAW · Gemeinsamer Fehler**

> Die Fehlerzahl der gesamten Kette ist höchstens die Summe der drei Fehlerzahlen.

*Lean:* `Research.LinkStudy.Composition.accumulated` · *Geltung:* Dieselben Startfälle. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Keine Unabhängigkeit erforderlich.

**KM-1527 · LAW · Untere Schranke für Ketten**

> Die Zahl gemeinsamer Erfolge beträgt mindestens die Summe der Einzelzahlen abzüglich zweier Stichprobengrößen.

*Lean:* `Research.LinkStudy.Composition.joint_floor` · *Geltung:* Drei Teilmengen derselben Fälle. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kettenraten plausibilisieren.

**KM-1528 · SUF · Rücktransport von Fehlern**

> Eine injektive Zuordnung vervielfacht die Zahl schlechter Zwischenwerte beim Rücktransport nicht.

*Lean:* `Research.LinkStudy.Composition.transport` · *Geltung:* Gemeinsame Zuordnungen und Fallidentitäten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Permutationen berücksichtigen.

**KM-1529 · IMP · Gemeinsamer Engpass**

> Ein einziger fehlerhafter Zwischenwert kann vier Startfälle treffen.

*Lean:* `Research.LinkStudy.Composition.bottleneck` · *Geltung:* Viele Startwerte mit gleichem Nachfolger. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Injektivität prüfen.

**KM-1530 · IMP · Gleiche Teilraten**

> Dreimal drei Viertel Erfolg lassen ein oder drei gemeinsame Erfolge von vier zu.

*Lean:* `Research.LinkStudy.Composition.different_alignment` · *Geltung:* Fehler einmal deckungsgleich und einmal disjunkt. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Produkte der Raten vermeiden.

**KM-1531 · SUF · Gekappte Reserve**

> Das Minimum aus aktuellem Betrag und nichtnegativer Anforderung liefert eine zulässige Reserve, wenn ihre Summe ins Budget passt.

*Lean:* `Research.LocalDynamics.Budget.feasible` · *Geltung:* Eine aktuelle Kontaktliste. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schutz nach jeder Änderung neu prüfen.

**KM-1532 · SUF · Anteil der Anfangsstärke**

> Ein bezahlbarer Anteil aller Startbeträge bleibt auch nach Kappung an den aktuellen Beträgen bezahlbar.

*Lean:* `Research.LocalDynamics.Budget.start_fraction` · *Geltung:* Identitäten der aktuell berücksichtigten Kontakte, nichtnegativer Anteil. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-1531 · *Status:* bewiesen

*NERVA:* Kosten neuer Kontakte einbeziehen.

**KM-1533 · IMP · Zu hohe Reserve**

> Überschreitet die Summe geschützter Beträge das Budget, ist keine gleichzeitige Einhaltung möglich.

*Lean:* `Research.LocalDynamics.Budget.impossible` · *Geltung:* Dieselbe Kontaktmenge und Einheit. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Widersprüchliche Vorgaben erkennen.

**KM-1534 · LAW · Unveränderte Zeile**

> Bei ausreichendem Budget bleibt jedes Gewicht erhalten.

*Lean:* `Research.LocalDynamics.Budget.identity` · *Geltung:* Endliche Liste, Kürzung nur bei Überschuss. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Drift ohne Anlass ausschließen.

**KM-1535 · LAW · Proportionaler Abbau**

> Bei Überschuss wird nur der ungeschützte Anteil mit dem Verhältnis der freien Budgets multipliziert.

*Lean:* `Research.LocalDynamics.Budget.proportional` · *Geltung:* Zulässige Reserven, exakte Arithmetik. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kürzungsfaktoren prüfen.

**KM-1536 · LAW · Kürzungsfaktor**

> Der Faktor liegt bei Überschuss zwischen null einschließlich und eins ausschließlich.

*Lean:* `Research.LocalDynamics.Budget.factor` · *Geltung:* Die Reserven passen ins Budget. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Grenzfälle dokumentieren.

**KM-1537 · LAW · Garantierter Rest**

> Nach Kürzung bleibt jeder Betrag mindestens auf seiner aktuellen Reserve.

*Lean:* `Research.LocalDynamics.Budget.protected_floor` · *Geltung:* Zulässige Reserve zum Prüfzeitpunkt. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lokalen Schutz nachweisen.

**KM-1538 · LAW · Kontaktweise Begrenzung**

> Kein Gewicht wächst im Betrag durch die Kürzung.

*Lean:* `Research.LocalDynamics.Budget.nonincreasing` · *Geltung:* Zulässige Reserven je Kontakt. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1535, KM-1536 · *Status:* bewiesen

*NERVA:* Potenzierung separat messen.

**KM-1539 · LAW · Keine Wiederbelebung**

> Ein Kontakt mit Stärke null bleibt bei der Kürzung null.

*Lean:* `Research.LocalDynamics.Budget.no_creation` · *Geltung:* Zulässige Reserve. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1538 · *Status:* bewiesen

*NERVA:* Reaktivierung gesondert untersuchen.

**KM-1540 · LAW · Polarität**

> Das Produkt des alten und neuen Gewichts bleibt nichtnegativ.

*Lean:* `Research.LocalDynamics.Budget.polarity` · *Geltung:* Zulässige Reserven, Vorzeichen des Vorschlags. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erregende und hemmende Beiträge unterscheiden.

**KM-1541 · LAW · Exakte Endsumme**

> Die Summe absoluter Gewichte nach der Kürzung entspricht dem Minimum aus vorgeschlagener Summe und Budget.

*Lean:* `Research.LocalDynamics.Budget.exact_mass` · *Geltung:* Zulässige Reserven, ein Fensterende. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1535, KM-1534 · *Status:* bewiesen

*NERVA:* Kontaktbilanz prüfen.

**KM-1542 · LAW · Fixpunkte der Kürzung**

> Genau die zulässigen Gewichtssummen lassen die Zeile unverändert.

*Lean:* `Research.LocalDynamics.Homeostasis.fixed_iff` · *Geltung:* Feste Vorschläge und gültige Reserve. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1534, KM-1541 · *Status:* bewiesen

*NERVA:* Fixpunkte des Einzelschritts kennzeichnen.

**KM-1543 · LAW · Wiederholte Kürzung**

> Ein zweiter Schritt mit identischem Budget und ohne weitere Änderung lässt die erste Ausgabe unverändert.

*Lean:* `Research.LocalDynamics.Budget.idempotent` · *Geltung:* Dieselben Kontakte. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1534, KM-1541 · *Status:* bewiesen

*NERVA:* Doppelte Anwendung testen.

**KM-1544 · LAW · Nullbudget**

> Das Budget null setzt alle eingeschlossenen Kontakte auf null.

*Lean:* `Research.LocalDynamics.Budget.zero_budget` · *Geltung:* Zulässige Reserve. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1541 · *Status:* bewiesen

*NERVA:* Ausfallkontrolle begründen.

**KM-1545 · LAW · Rangfolge freier Anteile**

> Ein positives Restbudget erhält die strikte Rangfolge der ungeschützten Beträge.

*Lean:* `Research.LocalDynamics.Budget.rank_of_excess` · *Geltung:* Beträge abzüglich der jeweiligen Reserve. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Rangfolge der Gesamtbeträge getrennt messen.

**KM-1546 · LAW · Kritischer Zielbetrag**

> Die Bedingung für einen Mindestbetrag nach Kürzung lässt sich ohne Division durch den freien Gesamtbetrag prüfen.

*Lean:* `Research.LocalDynamics.Competition.crossing` · *Geltung:* Vorschlag über Budget und zulässige Reserve. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1535 · *Status:* bewiesen

*NERVA:* Signalverlust eingrenzen.

**KM-1547 · SUF · Geschütztes Signal**

> Eine hinreichend hohe aktuelle Reserve erhält den benötigten Kontaktbetrag.

*Lean:* `Research.LocalDynamics.Competition.floor_sufficient` · *Geltung:* Gültige Reserve ohne anschließenden Eingriff. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-1537 · *Status:* bewiesen

*NERVA:* Betrag vom Abruf trennen.

**KM-1548 · LAW · Bilanz des Verlustes**

> Die Summe der Kontaktverluste entspricht dem positiven Budgetüberschuss.

*Lean:* `Research.LocalDynamics.Competition.loss_budget` · *Geltung:* Absolute Beträge ohne weitere Änderungen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1541 · *Status:* bewiesen

*NERVA:* Gesamte Kürzung gegenprüfen.

**KM-1549 · IMP · Unterdrückter Kontakt**

> Zwei Einheitskontakte fallen bei Budget eins ohne Reserve auf die Hälfte. Eine gezielte Reserve kann einen Kontakt erhalten.

*Lean:* `Research.LocalDynamics.Competition.suppressed` · *Geltung:* Rechenbeispiel mit zwei Ausgängen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Signalverlust prüfen.

**KM-1550 · IMP · Verlust der Rangfolge**

> Verschiedene Beträge können bei Nullbudget gleich werden.

*Lean:* `Research.LocalDynamics.Competition.collapsed` · *Geltung:* Zwei positive Kontakte. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1544 · *Status:* bewiesen

*NERVA:* Positives Restbudget voraussetzen.

**KM-1551 · IMP · Gegensätzliche Gewichte**

> Eine vorzeichenbehaftete Summe null kann die Betragssumme zwei verbergen.

*Lean:* `Research.LocalDynamics.Competition.signed_cancellation` · *Geltung:* Ein positiver und ein negativer Kontakt. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beträge bilanzieren.

**KM-1552 · IMP · Enthemmung durch Kürzung**

> Die Begrenzung hemmender Ausgänge kann am nachgeschalteten Ziel einen Schwellenübertritt ermöglichen.

*Lean:* `Research.LocalDynamics.Competition.disinhibition` · *Geltung:* Fester erregender Beitrag und zwei hemmende Ausgänge derselben Quelle. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nettoantrieb zusätzlich messen.

**KM-1553 · IMP · Zwischenzeitlicher Überschuss**

> Ein Endbudget eins erlaubt zuvor beliebig große vorgeschlagene Beträge.

*Lean:* `Research.LocalDynamics.Competition.within_window` · *Geltung:* Eine einzelne Fenstergrenze. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1541 · *Status:* bewiesen

*NERVA:* Verlauf getrennt prüfen.

**KM-1554 · LAW · Ausgangsbudget**

> Jede Quelle hält nach eigener Kürzung die individuelle Betragssumme ein.

*Lean:* `Research.LocalDynamics.Flow.projected` · *Geltung:* Gültige Reserven je Quelle, Matrix mit Zielindex zuerst. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1541 · *Status:* bewiesen

*NERVA:* Matrixrichtung prüfen.

**KM-1555 · LAW · Wechselnde Kontaktmengen**

> Auch bei wechselnder Zahl der Kontakte gilt die Budgetgrenze an jedem geprüften Ende.

*Lean:* `Research.LocalDynamics.Flow.variable_topology` · *Geltung:* Jeweils neu erfüllte Reservebedingungen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1541 · *Status:* bewiesen

*NERVA:* Gültigkeit nach Wachstum prüfen.

**KM-1556 · LAW · Gesamter Signalfluss**

> Die absolute Ausgabesumme ist höchstens die Summe der mit lokalen Ausgangsbudgets gewichteten Eingangsbeträge.

*Lean:* `Research.LocalDynamics.Flow.weighted_total` · *Geltung:* Lineare Übertragung auf endlich vielen Zellen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Quellbeiträge abschätzen.

**KM-1557 · LAW · Exakte Gesamtverstärkung**

> Ein einheitliches Ausgangsbudget entspricht genau der oberen Schranke für die Verstärkung der Betragssumme über alle Eingänge.

*Lean:* `Research.LocalDynamics.Flow.total_iff` · *Geltung:* Lineare Matrix, alle Testanregungen zulässig. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1556 · *Status:* bewiesen

*NERVA:* Einzelquellen getrennt anregen.

**KM-1558 · LAW · Einzelne Zielspitze**

> Das Eingangsbudget begrenzt genau den größten Zielbetrag bei Eingängen bis Betrag eins.

*Lean:* `Research.LocalDynamics.Flow.target_iff` · *Geltung:* Lineares Einzelschrittmodell. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zielspitzen getrennt messen.

**KM-1559 · LAW · Veränderliche Kopplung**

> Nach n linearen Schritten ist die Betragssumme durch die Anfangssumme mal q hoch n begrenzt.

*Lean:* `Research.LocalDynamics.Flow.switched` · *Geltung:* Einheitliches Ausgangsbudget q, keine Zusatzanregung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1556 · *Status:* bewiesen

*NERVA:* Stabilitätsbereich kennzeichnen.

**KM-1560 · SUF · Abklingen ohne Zusatzantrieb**

> Ein durchgängig gemeinsames Ausgangsbudget kleiner eins erzwingt Abklingen der Betragssumme.

*Lean:* `Research.LocalDynamics.Flow.decay` · *Geltung:* Nichtnegatives Budget, wechselnde lineare Kopplungen auf fester Zellmenge. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1556 · *Status:* bewiesen

*NERVA:* Stille als möglichen Nebeneffekt prüfen.

**KM-1561 · IMP · Konzentrierte Anregung**

> Zwei getrennte Quellen mit Ausgangsbudget eins können eine Zelle mit Betrag zwei anregen.

*Lean:* `Research.LocalDynamics.Flow.convergence` · *Geltung:* Drei Zellen ohne Selbstkontakte. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Einströmende Ladung messen.

**KM-1562 · IMP · Verteilte Anregung**

> Ein Eingangsbudget eins schließt größere Ausgangssummen einer Quelle nicht aus.

*Lean:* `Research.LocalDynamics.Flow.divergence` · *Geltung:* Transponiertes Dreizellbeispiel. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1561 · *Status:* bewiesen

*NERVA:* Beide Budgetrichtungen vergleichen.

**KM-1563 · IMP · Pendelnde Aktivität**

> Gleichzeitige Eingangs- und Ausgangsgrenzen eins erlauben einen Zweierzyklus.

*Lean:* `Research.LocalDynamics.Flow.bounded_cycle` · *Geltung:* Zwei wechselseitig gekoppelte lineare Zellen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beschränkung und Konvergenz trennen.

**KM-1564 · LAW · Lokale Beobachtung**

> Gleiche Werte auf allen beobachteten Stellen genügen für gleiche lokale Aktivität.

*Lean:* `Research.LocalDynamics.Homeostasis.local_observation` · *Geltung:* Endlicher gewichteter Ausschnitt. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Räumliche Lokalität prüfen.

**KM-1565 · LAW · Bereich des Mittels**

> Ein normiertes nichtnegatives Aktivitätsmittel bleibt im gemeinsamen Wertebereich.

*Lean:* `Research.LocalDynamics.Homeostasis.band` · *Geltung:* Gewichte summieren sich zu eins. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Einheiten und Grenzen erhalten.

**KM-1566 · LAW · Lokaler Messfehler**

> Eine einheitliche obere Fehlergrenze gilt auch für das lokale Aktivitätsmittel.

*Lean:* `Research.LocalDynamics.Homeostasis.robust` · *Geltung:* Derselbe normierte nichtnegative Kern. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1565 · *Status:* bewiesen

*NERVA:* Schwellenabstand prüfen.

**KM-1567 · LAW · Beschränkte Schwelle**

> Jede Aktualisierung endet innerhalb der vorgegebenen Schwellenwerte.

*Lean:* `Research.LocalDynamics.Homeostasis.clipped` · *Geltung:* Geordnete Grenzwerte. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Numerische Grenzen prüfen.

**KM-1568 · LAW · Starke Aktivität**

> Bei Aktivität über dem Band steigt die Schwelle genau unterhalb der Obergrenze streng.

*Lean:* `Research.LocalDynamics.Homeostasis.overactive` · *Geltung:* Positive Schrittweite, zulässige alte Schwelle. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Sättigung der Regel messen.

**KM-1569 · LAW · Schwache Aktivität**

> Bei Aktivität unter dem Band sinkt die Schwelle genau oberhalb der Untergrenze streng.

*Lean:* `Research.LocalDynamics.Homeostasis.underactive` · *Geltung:* Positive Schrittweite, geordnetes Band. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Regulation in Stille prüfen.

**KM-1570 · IMP · Stille trotz Anpassung**

> Ein Antrieb unterhalb der niedrigsten zulässigen Schwelle erreicht auch die angepasste Schwelle nicht.

*Lean:* `Research.LocalDynamics.Homeostasis.inactive_floor` · *Geltung:* Gleichbleibender Antrieb, kein weiterer Beitrag. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1567 · *Status:* bewiesen

*NERVA:* Ursachen von Stille trennen.

**KM-1571 · IMP · Verdeckte Extreme**

> Ein mittlerer Wert von einer Hälfte ist mit einer stillen und einer maximal aktiven Zelle vereinbar.

*Lean:* `Research.LocalDynamics.Homeostasis.hidden_extremes` · *Geltung:* Gleichgewichtetes Zweizellmodell. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Einzelaktivitäten mitliefern.

**KM-1572 · IMP · Pendelnde Schwelle**

> Zwei Schwellenwerte können sich trotz eines neutralen Aktivitätsbands abwechseln.

*Lean:* `Research.LocalDynamics.Homeostasis.oscillation` · *Geltung:* Binäre Antwort bei konstantem Antrieb. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schrittweite und Bandbreite vergleichen.

**KM-1573 · LAW · Zusätzlich erfasste Paare**

> Die längere Paarungszeit erfasst genau die neu eingeschlossenen positiven Zeitdifferenzen.

*Lean:* `Research.LocalDynamics.Association.extra_pairs` · *Geltung:* Offene zeitliche Obergrenze. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zufallspaarungen mitmessen.

**KM-1574 · IMP · Untrennbare Paarzeiten**

> Ein Fenster ab der Ankunft kann einen späteren Effekt nicht allein von einem näheren positiven Effekt trennen.

*Lean:* `Research.LocalDynamics.Association.no_timing_separation` · *Geltung:* Beide Ereignisse nach derselben Ankunft. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitselektivität begrenzen.

**KM-1575 · LAW · Beschränkte Konsolidierung**

> Die Mischung zweier Werte im selben Intervall bleibt dort.

*Lean:* `Research.LocalDynamics.Association.invariant` · *Geltung:* Mischfaktor von null bis eins. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Spurenbereiche prüfen.

**KM-1576 · LAW · Konstanter lokaler Antrieb**

> Die Differenz zur konstanten Eingabe sinkt mit der n-ten Potenz des Behaltefaktors im Betrag bei einem Faktor unter eins und mindestens null.

*Lean:* `Research.LocalDynamics.Association.closed` · *Geltung:* Lineare Spur und konstanter Antrieb. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wirksame Zeitskalen berechnen.

**KM-1577 · LAW · Gemeinsame Gedächtnisquote**

> Alte und neue Mindestanteile a und b werden genau für eine Restspur zwischen a und 1−b erreicht.

*Lean:* `Research.LocalDynamics.Association.joint_iff` · *Geltung:* Gleiche Behaltefaktoren, entgegengesetzte Antriebe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1576 · *Status:* bewiesen

*NERVA:* Erwerb und Erhalt gemeinsam ausweisen.

**KM-1578 · IMP · Zu hohe gemeinsame Anforderung**

> Mindestanteile mit Summe größer eins sind im symmetrischen Zweispurmodell unerfüllbar.

*Lean:* `Research.LocalDynamics.Association.incompatibility` · *Geltung:* Gleicher Behaltefaktor, komplementäre Spurwerte. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1577 · *Status:* bewiesen

*NERVA:* Reichweite des Modells begrenzen.

**KM-1579 · SUF · Verschiedene Zeitskalen**

> Nach vier Schritten erlauben 0,99 und 0,5 in getrennten Spuren zugleich mindestens neun Zehntel Erhalt und Erwerb.

*Lean:* `Research.LocalDynamics.Association.different_clocks` · *Geltung:* Vorgegebene Trennung und Zuweisung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Autonome Zuweisung gesondert prüfen.

**KM-1580 · LAW · Geschwindigkeit und Erhalt**

> Kleinerer Behaltefaktor beschleunigt den Neuerwerb und vermindert bei gleicher Zeit den alten Rest.

*Lean:* `Research.LocalDynamics.Association.faster_forgets` · *Geltung:* Konstante gegensätzliche Antriebe über positive Dauer. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1576 · *Status:* bewiesen

*NERVA:* Beide Spuren messen.

**KM-1581 · LAW · Abklingende Lernspur**

> Bei ausschließlich abklingendem Antrieb begrenzt eine endliche geometrische Summe den langsamen Registerwert.

*Lean:* `Research.LocalDynamics.Association.transient_ceiling` · *Geltung:* Langsames Register anfangs null, schneller Faktor unter eins. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unzureichende Übertragung erkennen.

**KM-1582 · NEC · Erforderliche Zweigladung**

> Mindestens m aktive Teilzweige erfordern Gesamtladung mindestens m mal Zweigschwelle.

*Lean:* `Research.LocalDynamics.Dendrites.required` · *Geltung:* Nichtnegative Beiträge und Zweigschwelle. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lokale Summationsbedingungen prüfen.

**KM-1583 · SUF · Paarung im Teilzweig**

> Zwei lokale Schwellen trennen gleiche von verschiedenen binären Eingängen.

*Lean:* `Research.LocalDynamics.Dendrites.pair_detector` · *Geltung:* Vorgegebene Kontaktverteilung und Schwellen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nichtlineare Integration isolieren.

**KM-1584 · IMP · Grenze einer Summenschwelle**

> Die Gleichheit zweier binärer Eingänge lässt sich mit getrennten Beiträgen und einer einzigen Summenschwelle nicht erkennen.

*Lean:* `Research.LocalDynamics.Dendrites.no_linear_detector` · *Geltung:* Beliebige reelle Einzelbeiträge, gemeinsame Schwelle. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vergleichsmodell definieren.

**KM-1585 · IMP · Räumliche Verteilung**

> Gleiche positive Gesamtladung kann je nach Verteilung eine oder keine Teilzweigschwelle erreichen.

*Lean:* `Research.LocalDynamics.Dendrites.spread_loses` · *Geltung:* Zwei Summationsorte. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontaktverteilung variieren.

**KM-1586 · LAW · Zeitliche Koinzidenz**

> Bei beschränkter Zeitstreuung entscheidet der größte zulässige Abstand über sicheren Schwellenübertritt.

*Lean:* `Research.LocalDynamics.Dendrites.robust_gap` · *Geltung:* Zwei Beiträge, exponentieller Zerfall, zweiter Beitrag unterschwellig. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Streuungsgrenze bestimmen.

**KM-1587 · SUF · Stille eines isolierten Modells**

> Ein anfangs unterschwelliges Signal mit reinem Zerfall überschreitet die positive Schwelle nie.

*Lean:* `Research.LocalDynamics.Replay.isolated_quiet` · *Geltung:* Positiver Zerfallsfaktor unter eins. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zusätzlichen Antrieb identifizieren.

**KM-1588 · LAW · Selektive Wiederkehr**

> Bei gleichem Zerfall trennt der kritische konstante Antrieb das spätere Erreichen vom dauerhaften Ausbleiben.

*Lean:* `Research.LocalDynamics.Replay.selective_crossing` · *Geltung:* Zwei anfangs unterschwellige skalare Verläufe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitpunkt und Identität weiter prüfen.

**KM-1589 · IMP · Veränderte Reihenfolge**

> Gleich häufige Ereignisse lassen verschiedene erste Ereignisse zu.

*Lean:* `Research.LocalDynamics.Replay.same_counts` · *Geltung:* Zwei vertauschte Kennungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Reihenfolge protokollieren.

**KM-1590 · IMP · Zeitlich gestreckte Wiederholung**

> Dieselbe Ereignisfolge mit einem zusätzlichen Leerschritt kann eine Paaränderung verlieren.

*Lean:* `Research.LocalDynamics.Replay.same_order_different_update` · *Geltung:* Endliches offenes Paarfenster. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Abstände zusätzlich prüfen.

**KM-1591 · LAW · Mindestzahl an Paarungen**

> Eine Mindeststärke verlangt eine hinreichende Obergrenze und genügend aufsummierte positive Paaränderungen.

*Lean:* `Research.LocalDynamics.Replay.enough_pairs` · *Geltung:* Konstante nichtnegative Zunahmen ohne andere Eingriffe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wirkung der Wiederholung eingrenzen.

**KM-1592 · LAW · Gemeinsame Verstärkung**

> Ein gemeinsamer positiver Faktor verschiebt die wirksame Schwelle und erhält die Rangfolge.

*Lean:* `Research.LocalDynamics.Relay.shared_gain` · *Geltung:* Zwei lineare Kanäle. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lautstärke von Selektion trennen.

**KM-1593 · LAW · Doppelte Kontextumkehr**

> Gegensätzliche Kontexte müssen die Schwelle erreichen und den jeweiligen Rangabstand überwinden.

*Lean:* `Research.LocalDynamics.Relay.reversal` · *Geltung:* Gleiche Reize und additive gegensinnige Einflüsse. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontextbedingungen paaren.

**KM-1594 · LAW · Robuste Weiterleitung**

> Ein sicherer Sieg verlangt Schwellenreserve mindestens ε und Rangabstand strikt größer als 2ε.

*Lean:* `Research.LocalDynamics.Relay.robust_iff` · *Geltung:* Unabhängig zulässige Fehler bis ε in beiden Kanälen. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleichstände als Verlust zählen.

**KM-1595 · IMP · Sättigung der Weiterleitung**

> Eine gemeinsame Kappung kann einen strikten Sieg in Gleichstand verwandeln.

*Lean:* `Research.LocalDynamics.Relay.masking` · *Geltung:* Zwei begrenzte Antworten. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kappung gesondert kontrollieren.

**KM-1596 · IMP · Kontext ohne Reiz**

> Gegensätzliche Kontextantriebe können ohne sensorischen Beitrag beide gewünschten Rangfolgen erzeugen.

*Lean:* `Research.LocalDynamics.Relay.context_only` · *Geltung:* Zwei additiv angeregte Kanäle. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unbegleiteten Kontext prüfen.

**KM-1597 · LAW · Gemeinsame Hemmung**

> Ein gleich großer Abzug entspricht einer erhöhten Schwelle bei erhaltener Rangordnung.

*Lean:* `Research.LocalDynamics.Relay.common_inhibition` · *Geltung:* Kein zusätzlicher nichtlinearer Eingriff. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Selektive Hemmung getrennt testen.

**KM-1598 · LAW · Vorhersagbare Wirkung**

> Die Wirkung ist aus der Aktionskopie genau dann rekonstruierbar, wenn gleiche Kopien gleiche Sollwirkungen verlangen.

*Lean:* `Research.LocalDynamics.Motor.predicts_iff` · *Geltung:* Deterministische Abbildungen der Absicht. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verfügbarkeit und Erwerb unterscheiden.

**KM-1599 · NEC · Unterscheidbare Absichten**

> Verschiedene Sollwirkungen erfordern verschiedene Kopien.

*Lean:* `Research.LocalDynamics.Motor.faithful_copy` · *Geltung:* Injektive Wirkungszuordnung. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-1598 · *Status:* bewiesen

*NERVA:* Informationsverlust prüfen.

**KM-1600 · LAW · Ersetzungsdiagnose**

> Bei bekannter Absicht lässt sich korrekte Zustellung aus der Antwort genau für injektive Wirkungen immer erkennen.

*Lean:* `Research.LocalDynamics.Motor.replacement` · *Geltung:* Jede Ersetzung möglich und eindeutige Beobachtung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kollidierende Effekte erfassen.

**KM-1601 · IMP · Fehlender Zustellungsbeleg**

> Dieselbe Kopie allein kann Erfolg und Ausfall nicht unterscheiden.

*Lean:* `Research.LocalDynamics.Motor.copy_only` · *Geltung:* Fixierte Kopie ohne Folgesignal. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ausführung separat beobachten.

**KM-1602 · IMP · Verspätet oder ausgefallen**

> Ein später einmaliger Effekt fehlt in jedem früheren Messzeitpunkt.

*Lean:* `Research.LocalDynamics.Motor.omitted_or_late` · *Geltung:* Endliche Beobachtungsfrist. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Fehlende von verspäteten Wirkungen trennen.

**KM-1603 · LAW · Erkennbarer Wirkungsabstand**

> Zwei geordnete skalare Effekte erlauben sichere Abweichungserkennung genau bei Abstand größer als der doppelte Fehlerradius.

*Lean:* `Research.LocalDynamics.Motor.robust_detection` · *Geltung:* Geschlossene Fehlerintervalle und symmetrischer Detektor. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Grenzwerte kontrollieren.

**KM-1604 · IMP · Mehrdeutige Ursache**

> Eine identische Beobachtung kann von einer eigenen Handlung oder einem externen Ereignis stammen.

*Lean:* `Research.LocalDynamics.Motor.indistinguishable_origins` · *Geltung:* Binäre Verknüpfung ohne Herkunftsmerkmal. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Aktionsunterbrechung und Fremdreiz vergleichen.

**KM-1605 · LAW · Gewöhnung bei Wiederholung**

> Bei fortgesetzter Einheitsanregung entspricht der wirksame Antrieb der n-ten Potenz des Behaltefaktors.

*Lean:* `Research.LocalDynamics.Habituation.repeated` · *Geltung:* Anfangsspur null und komplementäre Neuheitsantwort. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* KM-1576 · *Status:* bewiesen

*NERVA:* Abnahme im Verlauf messen.

**KM-1606 · LAW · Abnehmende Antwort**

> Bei einem Faktor strikt zwischen null und eins sinkt die direkte Antwort von Wiederholung zu Wiederholung.

*Lean:* `Research.LocalDynamics.Habituation.attenuated` · *Geltung:* Gleicher positiver Einheitsreiz. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* KM-1605 · *Status:* bewiesen

*NERVA:* Abnahme nicht als Lernerfolg zählen.

**KM-1607 · LAW · Erholung nach Pause**

> Eine positive Pause erhöht die erneute Antwort nach mindestens einer Erfahrung.

*Lean:* `Research.LocalDynamics.Habituation.rebound` · *Geltung:* Behaltefaktor zwischen null einschließlich und eins ausschließlich. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Pausendauer kontrollieren.

**KM-1608 · LAW · Kein Reiz**

> Fehlende Eingabe führt im multiplikativen Modell zu keinem direkten Antrieb.

*Lean:* `Research.LocalDynamics.Habituation.no_drive` · *Geltung:* Keine Eigenaktivität im Eingangsterm. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Reaktivierung unabhängig messen.

**KM-1609 · IMP · Vertrauter stärkerer Reiz**

> Ein vertrauter Reiz kann nach Ruhe eine größere Antwort auslösen als ein neuer schwächerer Reiz.

*Lean:* `Research.LocalDynamics.Habituation.false_novelty` · *Geltung:* Unterschiedliche Amplituden bei lokaler Gewöhnung. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Dosisangleichung prüfen.

**KM-1610 · IMP · Geteilte Gewöhnung**

> Verschiedene Reize mit gleichem Code können dieselbe reduzierte Antwort erhalten.

*Lean:* `Research.LocalDynamics.Habituation.alias_collision` · *Geltung:* Gemeinsame lokale Spur. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eingangskollisionen prüfen.

**KM-1611 · SUF · Endliche Abdeckung**

> Bei jeder Wahl einer bisher ungenutzten Aktion werden alle verfügbaren Aktionen spätestens nach ihrer Anzahl gewählt.

*Lean:* `Research.LocalDynamics.Exploration.coverage` · *Geltung:* Feste endliche Aktionsmenge. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Abdeckung messen.

**KM-1612 · SUF · Vorrang ungenutzter Aktionen**

> Ein strikt höherer Antrieb jeder ungenutzten Aktion genügt bei Maximalwahl für vollständige Abdeckung.

*Lean:* `Research.LocalDynamics.Exploration.coverage_of_margin` · *Geltung:* Alle Aktionen verfügbar, strikte lokale Rangfolge. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* KM-1611 · *Status:* bewiesen

*NERVA:* Entstehung des Vorrangs prüfen.

**KM-1613 · IMP · Wechselnde Folge derselben Aktion**

> Fortlaufend wechselnde Rückmeldung ist trotz dauernder Wiederholung derselben Aktion möglich.

*Lean:* `Research.LocalDynamics.Exploration.distraction` · *Geltung:* Zwei Aktionen, eine davon ungenutzt. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Neuheit von Exploration trennen.

**KM-1614 · LAW · Ausbleibende Wahl**

> Bei bedingter Mindestchance p ist der verbleibende Anteil ohne Besuch nach n Schritten höchstens (1−p) hoch n.

*Lean:* `Research.LocalDynamics.Exploration.miss_bound` · *Geltung:* Explizite rekursive Schranke und Startanteil eins. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Abhängige Wiederholungen getrennt prüfen.

**KM-1615 · LAW · Exakte Fortsetzung einer Sitzung**

> Eine Unterbrechung trennt den Lauf in zwei Teilfolgen mit gleichem Endzustand wie im ungeteilten Versuch, sofern die zweite am vollständigen Zustand der ersten beginnt.

*Lean:* `Research.Integrated.Continuity.resume` · *Geltung:* Deterministischer Schritt einschließlich Zufall, Verzögerungen und Umwelt. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nach dem Wiederanlauf auch Spuren und Nachrichten vergleichen.

**KM-1616 · SUF · Gleiche Präfixe**

> Gleiche Anfangszustände und Eingaben bis vor Schritt n liefern denselben Zustand bei n.

*Lean:* `Research.Integrated.Continuity.same_history` · *Geltung:* Identischer deterministischer Übergang. · *Annahmen:* — · *Ziele:* G0 Stabilität, G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Interventionskopien erst nach einem geprüften gemeinsamen Verlauf trennen.

**KM-1617 · LAW · Lückenlose Zeitstufen**

> Die Aktivitätsbedingung auf einem zusammenhängenden Intervall gilt genau dann, wenn sie im Anfangsteil und in der anschließenden Fortsetzung desselben Verlaufs gilt.

*Lean:* `Research.Integrated.Continuity.cover` · *Geltung:* Extern bewertete Prüfintervalle ohne Lücken oder Wechsel des Verlaufs. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwischenzeiten mitprüfen.

**KM-1618 · IMP · Endliche Betriebsdauer**

> Für jede endliche Zahl bestandener Prüfintervalle gibt es einen Verlauf mit Ausfall im direkt folgenden Intervall.

*Lean:* `Research.Integrated.Continuity.any_finite_run` · *Geltung:* Beliebige Aktivitätsprädikate ohne zusätzliche Stabilitätsannahme. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Langzeitbefunde bis zur ausgewiesenen Frist begrenzen.

**KM-1619 · LAW · Pause bis zur sensorischen Wirkung**

> Im offenen Paarfenster gilt genau dann zeitliche Zulassung, wenn die Summe aus Pause und Wirkungslatenz zwischen Kopierverzögerung und deren Summe mit der Spurbreite liegt.

*Lean:* `Research.Integrated.Continuity.pause_band` · *Geltung:* Nichtnegative ganzzahlige Zeiten auf derselben Uhr, gemeinsamer Ausgangszeitpunkt. · *Annahmen:* — · *Ziele:* G3 Assoziation, G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Laufzeit und simulierte Pausen getrennt erfassen.

**KM-1620 · IMP · Verspätete Wirkung**

> Zwei zusätzliche Zeiteinheiten verschieben eine Wirkung vom Inneren auf den ausgeschlossenen Rand einer vier Einheiten breiten Spur.

*Lean:* `Research.Integrated.Continuity.pause_can_destroy` · *Geltung:* Offenes Paarfenster mit Ankunft bei drei und Wirkung bei fünf. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei Ruhephasen die verbleibende Zeit bis zur Wirkung kontrollieren.

**KM-1621 · IMP · Gekoppelte äußere Anregung**

> Wenn Handlung und Außenreiz immer zusammen auftreten, können zwei auf diesen Fällen gleiche Modelle auf die Unterdrückung der Handlung verschieden reagieren.

*Lean:* `Research.Integrated.Continuity.cue_confound` · *Geltung:* Binäre Handlung und binärer Außenreiz. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei identischem Außenreiz die Handlung gezielt unterdrücken.

**KM-1622 · LAW · Fünf Befunde am selben Verlauf**

> Die um alle Ausfälle bereinigte Sitzungsmenge enthält genau die in allen fünf Anforderungen erfolgreichen zugelassenen Kennungen.

*Lean:* `Research.Integrated.Joint.joint_iff` · *Geltung:* Fünf Tests, eine feste endliche Grundgesamtheit, vollständige Sitzungsschlüssel. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation, G2 Gedächtnis, G3 Assoziation, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ergebnisse getrennter Lernverläufe getrennt kennzeichnen.

**KM-1623 · LAW · Untergrenze gemeinsamer Treffer**

> Die Anzahl gemeinsamer Treffer plus die Summe der Ausfälle pro Anforderung deckt wenigstens die Größe der Sitzungsmenge.

*Lean:* `Research.Integrated.Joint.failure_bound` · *Geltung:* Fünf Kriterien auf denselben Sitzungen. Ausfälle dürfen sich überschneiden. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation, G2 Gedächtnis, G3 Assoziation, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei bekannten Einzelergebnissen die Schnittmenge direkt messen.

**KM-1624 · SUF · Hinreichend wenige Ausfälle**

> Bleibt die Summe der Ausfälle strikt unter der Zahl der Sitzungen, besteht wenigstens eine Sitzung alle Kriterien.

*Lean:* `Research.Integrated.Joint.guarantee` · *Geltung:* Gemeinsame endliche Grundgesamtheit. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation, G2 Gedächtnis, G3 Assoziation, G14 Intrinsische Exploration · *Hängt ab von:* KM-1623 · *Status:* bewiesen

*NERVA:* Eine bestandene Sitzung begründet noch keine verlässliche Wiederholbarkeit.

**KM-1625 · IMP · Getrennte Erfolge bei vier von fünf**

> Jedes der fünf Kriterien kann in vier von fünf Sitzungen gelingen, während keines der fünf Protokolle alle Anforderungen erfüllt.

*Lean:* `Research.Integrated.Joint.isolated_passes` · *Geltung:* Jede Sitzung verfehlt genau eine andere Anforderung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation, G2 Gedächtnis, G3 Assoziation, G14 Intrinsische Exploration · *Hängt ab von:* KM-1622 · *Status:* bewiesen

*NERVA:* Einzelquoten stets mit gemeinsamer Erfolgszahl berichten.

**KM-1626 · LAW · Erhalt eigener neuer Zuordnungen**

> Gefordert sind eigene Exposition, anfängliches Verfehlen, Erfolg nach Erwerb und späterer Erfolg mit derselben Zuordnungskennung.

*Lean:* `Research.Integrated.Joint.durable_iff` · *Geltung:* Gleiche Fallkennungen und vergleichbare Prüfung zu allen Zeitpunkten. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Selbst erlebte Effekte und externe Demonstrationen unterscheiden.

**KM-1627 · LAW · Nenner des behaltenen Erwerbs**

> Die Zahl eigener, erhaltener neuer Treffer überschreitet die Gesamtzahl neuer Treffer nicht.

*Lean:* `Research.Integrated.Joint.exposure_bound` · *Geltung:* Feste Prüffälle, Erhalt an einem späteren Zeitpunkt. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1626 · *Status:* bewiesen

*NERVA:* Bei fehlendem Erwerb bleibt die Erhaltungsquote undefiniert.

**KM-1628 · IMP · Verlust zwischen zwei Erfolgen**

> Eine am Ende erhaltene neue Zuordnung kann bei einer Zwischenprobe fehlen.

*Lean:* `Research.Integrated.Joint.endpoint_relearning` · *Geltung:* Beobachtete Testerfolge mit stabilen Kennungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zur Prüfung lückenlosen Erhalts weitere Kontrollpunkte messen.

**KM-1629 · LAW · Erkundungsbreite im Paar**

> Ein positiver Unterschied der Anzahlen erreichter Funktionen liegt genau dann vor, wenn mehr Funktionen allein im aktiven als allein im eingefrorenen Arm erreicht werden.

*Lean:* `Research.Integrated.Exploration.breadth` · *Geltung:* Zwei endliche Mengen von Funktionskennungen derselben Paarung. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beidseitig nur in einem Arm erreichte Funktionen getrennt angeben.

**KM-1630 · LAW · Bilanz über Sitzungspaare**

> Die Summe der Funktionszahlen im aktiven Arm zuzüglich der ausschließlich eingefroren erreichten Fälle entspricht der umgekehrten Bilanz.

*Lean:* `Research.Integrated.Exploration.aggregate_balance` · *Geltung:* Paarweise vollständige Vergleichsmenge. Gezählt wird pro Sitzung. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gesamteffekt und Verteilung der Paardifferenzen getrennt ausweisen.

**KM-1631 · IMP · Scheingewinn durch Zusammenlegen**

> Eine größere Vereinigung aller erreichten Funktionen kann mit gleicher Funktionszahl in jedem Paar einhergehen.

*Lean:* `Research.Integrated.Exploration.pooled_mirage` · *Geltung:* Zwei Sitzungspaare mit jeweils einer erreichten Funktion. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den Vergleich an den Paaren führen.

**KM-1632 · IMP · Fehlende gemeinsame Startpaare**

> Identische Mengen von Netzstarts und Umweltstarts in zwei Armen können mit vollständig disjunkten Kombinationen einhergehen.

*Lean:* `Research.Integrated.Exploration.crossed_seeds` · *Geltung:* Zwei binäre Startfaktoren, je zwei Kombinationen. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beide Seeds zusammen mit Wiederholungsnummer und Versuchsbedingung prüfen.

**KM-1633 · SUF · Gleicher beschrittener Weg**

> Stimmen die Rückreize auf dem tatsächlich beschrittenen Weg überein, bleibt der Zustand gleich.

*Lean:* `Research.ActionChoice.History.observed_path` · *Geltung:* Deterministische Wahl und Aktualisierung, gleicher Start, Umweltantwort als Funktion aus Takt und Aktion. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nur erfahrene Unterschiede können die betrachtete Wahl verändern.

**KM-1634 · NEC · Voraussetzung verschiedener Entscheidungen**

> Unterschiedliche Entscheidungen aus gleichem Start erfordern eine frühere abweichende Rückmeldung auf dem ersten Verlauf.

*Lean:* `Research.ActionChoice.History.prior_discrepancy` · *Geltung:* Gleiche deterministische Regel, auch gleicher Zufallszustand. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G14 Intrinsische Exploration · *Hängt ab von:* KM-1633 · *Status:* bewiesen

*NERVA:* Ersten abweichenden Rückreiz suchen.

**KM-1635 · IMP · Unbemerkte Alternative**

> Zwei Umwelten können sich in der Antwort auf eine ungewählte Alternative unterscheiden und dennoch denselben Verlauf erzeugen.

*Lean:* `Research.ActionChoice.History.hidden_alternative` · *Geltung:* Zwei Entscheidungen und binäre Reize. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* KM-1633 · *Status:* bewiesen

*NERVA:* Nicht ausgeführte Handlungen gesondert untersuchen.

**KM-1636 · IMP · Kurzfristige Wahlumkehr**

> Eine vom vorigen Zustand unabhängige Reaktion kann bei Wechsel des Reizes umkehren.

*Lean:* `Research.ActionChoice.History.transient_reversal` · *Geltung:* Binäres Modell mit unmittelbarer Reaktion. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gemeinsamen Folgereiz nach verschiedener Erfahrung verwenden.

**KM-1637 · NEC · Übertragene Zustandsanteile**

> Unterschiedliche Antworten nach Übertragung eines Teilzustands in dieselbe Fortsetzung erfordern verschiedene übertragene Werte.

*Lean:* `Research.ActionChoice.History.transfer_requires_state` · *Geltung:* Fortsetzung und Auslese deterministisch, nur der extrahierte Anteil wird übertragen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lokal gespeicherte Anteile durch getrennte Übertragung eingrenzen.

**KM-1638 · LAW · Begrenzte Kontakterwartung**

> Bei lokaler Aktualisierung um ein Achtel des Fehlers bleiben Erwartungswerte im Einheitsintervall.

*Lean:* `Research.ActionChoice.Dendrite.bounded` · *Geltung:* Vorwert und Reiz sind normiert. Ohne Kopie bleibt der Vorwert bestehen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Rezeptoranregung vor der Aktualisierung normieren.

**KM-1639 · LAW · Fixpunkt bei Kopie**

> Bei vorliegender Kopie bleibt die Erwartung genau dann gleich, wenn sie den Eingang trifft.

*Lean:* `Research.ActionChoice.Dendrite.fixed_iff` · *Geltung:* Exakte reelle Arithmetik. · *Annahmen:* — · *Ziele:* G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Stillstand bei fehlender Kopie ist kein Beleg für richtige Vorhersage.

**KM-1640 · LAW · Erst messen, dann anpassen**

> Nach der Aktualisierung sind beide gleichgerichteten Fehlerbeträge auf sieben Achtel des vorherigen Werts gefallen.

*Lean:* `Research.ActionChoice.Dendrite.after_update` · *Geltung:* Eine Kopie, gleicher Eingang und Vergleich an demselben Kontakt. · *Annahmen:* — · *Ziele:* G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Reihenfolge der Messung und Aktualisierung festhalten.

**KM-1641 · LAW · Erwartung nach mehreren Kopien**

> Bei gleichbleibendem Eingang ist die Abweichung vom Eingang nach k Kopien das (7/8) hoch k-Fache der anfänglichen Abweichung.

*Lean:* `Research.ActionChoice.Dendrite.copy_count` · *Geltung:* Andere Takte enthalten keine Kopie für diese Zelle. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ausführungshäufigkeit und Zeitablauf auseinanderhalten.

**KM-1642 · IMP · Reihenfolge zweier Folgen**

> Zwei vertauschte binäre Folgen gleicher Häufigkeit liefern um ein Vierundsechzigstel verschiedene Erwartungen.

*Lean:* `Research.ActionChoice.Dendrite.alternating_order` · *Geltung:* Start bei null, zwei Kopien mit Rückreizen null und eins. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Häufigkeiten allein bestimmen den lokalen Zustand nicht.

**KM-1643 · LAW · Ausbleibender Eingang**

> Bei Stille nach einer Kopie entspricht der fehlende Anteil der bisherigen Erwartung, der neue Anteil ist null und die Erwartung fällt auf sieben Achtel.

*Lean:* `Research.ActionChoice.Dendrite.omission` · *Geltung:* Nichtnegative Erwartung, Eingang null. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei anfänglich fehlender Erwartung entsteht keine spezifische Auslassungshemmung.

**KM-1644 · LAW · Wiederkehr nach Auslassungen**

> Bei vorher voller Erwartung hat die Wiederkehr eines vollen Signals nach n stillen Kopien einen Neuheitsanteil von eins minus (7/8) hoch n.

*Lean:* `Research.ActionChoice.Dendrite.novelty_after_silence` · *Geltung:* Volle Amplitude eins, stiller Rückreiz null. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein vertrauter Reiz kann erneut den Neuheitsstrom auslösen.

**KM-1645 · LAW · Begrenzte motorische Adaptation**

> Der lokale Belastungswert bleibt unter der Aktualisierung zwischen null und vier.

*Lean:* `Research.ActionChoice.Current.adapt_bound` · *Geltung:* Pro Takt bleibt drei Viertel des Werts erhalten und höchstens eine Kopie kommt hinzu. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wiederholungen und Ruhe mit identischer Uhr vergleichen.

**KM-1646 · LAW · Wiederholungsbelastung**

> Ab null ist die Belastung nach n aufeinanderfolgenden Kopien viermal eins minus viermal (3/4) hoch n.

*Lean:* `Research.ActionChoice.Current.repeated_load` · *Geltung:* Derselbe motorische Ausgang erhält in jedem Takt eine Kopie. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Hohe lokale Ermüdung kann auch bei unverändertem Gewicht entstehen.

**KM-1647 · LAW · Zeit der letzten Kopie**

> Eine Kopie am zweiten statt am ersten von zwei Takten erhöht den Endwert der Adaptation um ein Viertel.

*Lean:* `Research.ActionChoice.Current.load_order` · *Geltung:* Ein gemeinsamer beliebiger Startwert und genau eine Kopie. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wiederholungsmuster zusätzlich zu Häufigkeiten prüfen.

**KM-1648 · LAW · Fallender Zusatzbeitrag**

> Derselbe positive Zuwachs erzeugt bei höherem Vorwert einen kleineren Zuwachs nach Sättigung.

*Lean:* `Research.ActionChoice.Current.decreasing_gain` · *Geltung:* Nichtnegative Summen, Sättigung s geteilt durch eins plus s. · *Annahmen:* — · *Ziele:* G0 Stabilität, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Große Unterschiede der Eingangssumme können nur kleine Stromunterschiede bewirken.

**KM-1649 · SUF · Hemmung bei fehlendem Reiz**

> Ein positiver Fehlbetrag ohne Neuheitsanteil liefert unter erregungsfreier Rückkehr einen strikt negativen Zusatzstrom.

*Lean:* `Research.ActionChoice.Current.silent_inhibition` · *Geltung:* Positiver Hemmfaktor und nichtnegative Ermüdung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage betrifft den Strom vor der nächsten Reaktion.

**KM-1650 · SUF · Ermüdung begrenzt Neuheit**

> Erreicht die Ermüdungshemmung die maximale Erregungsstärke, kann selbst ein rein neuer Reiz keinen positiven Zusatzstrom erzeugen.

*Lean:* `Research.ActionChoice.Current.surprise_blocked` · *Geltung:* Ohne langsame Nachwirkung, nichtnegative Erregungsstärke. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Signalerkennung und Wiederholung voneinander trennen.

**KM-1651 · LAW · Räumliche Vertauschung**

> Bei zwei vertauschten vollen und leeren Kontakten sind die Fehlersummen gleich und die Stromänderung gegenüber einem Treffer ist negativ.

*Lean:* `Research.ActionChoice.Current.spatial_swap` · *Geltung:* Die Hemmung ist stärker als die Erregung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleiche Gesamtaktivität schließt einen lokal wirksamen Unterschied nicht aus.

**KM-1652 · LAW · Abstand zur Auslöseschwelle**

> Das Verschwinden einer vorherigen statischen Schwellenüberschreitung erfordert und genügt einer Absenkung über den bisherigen Überschuss hinaus.

*Lean:* `Research.ActionChoice.Current.suppressed_iff` · *Geltung:* Einzelne additive Schwelle ohne Zeitintegration. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vor und nach dem Zusatzstrom verbleibenden Abstand messen.

**KM-1653 · IMP · Trotz Hemmung weiter aktiv**

> Ein negativer Zusatzstrom kann die Aktivität oberhalb der Schwelle belassen.

*Lean:* `Research.ActionChoice.Current.unchanged_choice` · *Geltung:* Einzelne Schwelle eins bei vorherigem Eingang vier. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein negativer Strom beweist keine geänderte Handlung.

**KM-1654 · LAW · Bilanz lokaler Unterschiede**

> Die Differenz beider Fehlersummen ist der Gesamtüberschuss, ihre Summe ist die Summe der absoluten Kontaktfehler.

*Lean:* `Research.ActionChoice.Comparison.balance` · *Geltung:* Endliche Menge gleicher Rezeptoradressen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Räumliche und mengenbezogene Fehler getrennt beobachten.

**KM-1655 · LAW · Kontaktweise stärkere Erwartung**

> Bei identischem Eingang kann eine an keiner Stelle kleinere Erwartung den direkten Zusatzstrom nicht erhöhen.

*Lean:* `Research.ActionChoice.Comparison.higher_expectation` · *Geltung:* Nichtnegative Erregungs- und Hemmungsfaktoren, identische motorische Belastung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei Erwartungsvergleich die Stromhöhe als mögliche Erklärung kontrollieren.

**KM-1656 · SUF · Drei aufeinanderfolgende Kopien**

> Spätestens bei der dritten direkt aufeinanderfolgenden Kopie ist der Zusatzstrom negativ.

*Lean:* `Research.ActionChoice.Comparison.triple_copy` · *Geltung:* Nichtnegative vorherige Belastung, direkte Faktoren 0,24 und 0,85, Ermüdungsfaktor 0,12. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine zusätzliche hemmende Spur kann diese Schranke nur verstärken.

**KM-1657 · LAW · Langsame lokale Hemmung**

> Die geglättete gesättigte Fehlersumme bleibt im Einheitsintervall.

*Lean:* `Research.ActionChoice.Slow.slow_bound` · *Geltung:* Anfangsspur im Einheitsintervall, Fehlbetrag nichtnegativ. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den alten und den aktuellen Wert im selben Takt unterscheiden.

**KM-1658 · LAW · Unmittelbarer und späterer Anteil**

> Im gemeinsamen Arm beträgt der wirksame Faktor der aktuellen gesättigten Fehlersumme 1,05, der Faktor der alten langsamen Spur 1,4.

*Lean:* `Research.ActionChoice.Slow.effective` · *Geltung:* Aktualisierung der langsamen Spur vor dem Strom mit den kalibrierten Faktoren. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beim Vergleich mit dem kurzen Arm ändert sich auch die momentane Hemmung.

**KM-1659 · LAW · Nachwirkung ohne Kopie**

> Ohne Kopie beträgt der Zusatzstrom minus 0,09 mal alte Belastung minus 1,4 mal alte Hemmspur.

*Lean:* `Research.ActionChoice.Slow.no_copy` · *Geltung:* Beide unmittelbaren Fehlersummen sind ohne Kopie null. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G14 Intrinsische Exploration · *Hängt ab von:* KM-1658 · *Status:* bewiesen

*NERVA:* Inaktive Motorpole können weiter gehemmt werden.

**KM-1660 · LAW · Abklingen nach einer Auslassung**

> Ohne weitere fehlende Anteile bleibt nach k Takten der Faktor (7/8) hoch k der langsamen Spur.

*Lean:* `Research.ActionChoice.Slow.persistence` · *Geltung:* Keine weitere Zuführung und exakte Arithmetik. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die ältere Erwartung q und die nachwirkende Hemmung tragen verschiedene Informationen.

**KM-1661 · LAW · Stromgrenzen bei Kopie**

> Der kalibrierte Zusatzstrom des gemeinsamen Arms liegt strikt zwischen minus 2,93 und 0,12.

*Lean:* `Research.ActionChoice.Slow.current_range` · *Geltung:* Aktuelle Belastung zwischen eins und vier, alte langsame Spur im Einheitsintervall, endliche nichtnegative Fehlersummen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1658 · *Status:* bewiesen

*NERVA:* Die Grenzen gelten für den lokalen Strom, nicht für das Membranpotential.

**KM-1662 · LAW · Eingriff mit Erwartung null**

> Das Ausschalten der Erwartung kann bei festgehaltenen übrigen Variablen den motorischen Zusatzstrom nur erhöhen oder gleich lassen.

*Lean:* `Research.ActionChoice.Slow.fresh_upper` · *Geltung:* Nichtnegative Erwartungen, gleiches Bild, gleiche alte Hemmspur und gleiche aktuelle Belastung. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G14 Intrinsische Exploration · *Hängt ab von:* KM-1658, KM-1655 · *Status:* bewiesen

*NERVA:* Ein Wahlwechsel kann auf der allgemeinen Stromhöhe beruhen.

**KM-1663 · LAW · Gleiche Erwartungssumme**

> Bei erhaltener Erwartungssumme ändern sich fehlende und zusätzliche Anteile um denselben Betrag.

*Lean:* `Research.ActionChoice.Slow.equal_mass` · *Geltung:* Ein gemeinsames Eingangsbild und zwei Erwartungsfelder auf denselben Stellen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-1654 · *Status:* bewiesen

*NERVA:* Permutation und Nullsetzung der Erwartung getrennt prüfen.

**KM-1664 · LAW · Permutation bei Stille**

> Bleibt der gesamte Eingang aus, ist der momentane Zusatzstrom für jede nichtnegative Erwartung gleicher Summe identisch.

*Lean:* `Research.ActionChoice.Slow.blank_rotation` · *Geltung:* Exakte Summen, gleiche Kopie, gleiche alte Spuren. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* KM-1658 · *Status:* bewiesen

*NERVA:* Stille kann die örtliche Anordnung der Erwartung in dieser Probe nicht testen.

**KM-1665 · IMP · Vorzeichen der Adressrotation**

> Der Zuwachs beider Fehlersummen um dieselbe Einheit kann den Strom je nach Ausgangslage erhöhen oder senken.

*Lean:* `Research.ActionChoice.Slow.rotation_reversal` · *Geltung:* Die konkreten Summenpaare beginnen bei (0,0) oder (0,16). · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G13 Selektive Aufmerksamkeit · *Hängt ab von:* KM-1658 · *Status:* bewiesen

*NERVA:* Das Vorzeichen einer Umordnung erst mit den Ausgangssummen auswerten.

**KM-1666 · LAW · Fehlende Gelegenheit**

> Der Anteilswert ist genau bei leerem Nenner undefiniert.

*Lean:* `Research.ActionChoice.Controls.undefined_iff_zero` · *Geltung:* Nichtnegative ganzzahlige Beobachtungen. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Keine Aktion und kein blockierter Versuch bei vorhandenen Aktionen auseinanderhalten.

**KM-1667 · IMP · Umgekehrte Rangfolge bei anderem Nenner**

> Drei statt vier Treffer in zehn Takten können bei vier gegenüber acht Befehlen einen höheren Anteil je Befehl ergeben.

*Lean:* `Research.ActionChoice.Controls.denominator_reversal` · *Geltung:* Gleiche Frist, unterschiedliche Zahl abgegebener Befehle. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beide Anteile messen.

**KM-1668 · LAW · Gekreuzter Wahlvergleich**

> Ein Kontrast aus entgegengesetzten Zuordnungen entfernt additive Einflüsse je Alternative und je Phase.

*Lean:* `Research.ActionChoice.Controls.bias_cancels` · *Geltung:* Zwei mal zwei reelle Messungen in rationaler Darstellung mit separaten additiven Effekten. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wechselwirkungen und zeitliche Überträge können erhalten bleiben.

**KM-1669 · IMP · Positiver Kontrast ohne Präferenzumkehr**

> Eine Abschwächung derselben Präferenz kann einen positiven gekreuzten Kontrast erzeugen.

*Lean:* `Research.ActionChoice.Controls.positive_without_reversal` · *Geltung:* Zwei alternative Entscheidungen und zwei Belegungen. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beide Richtungen einzeln prüfen.

**KM-1670 · SUF · Fehlergrenze einer Präferenz**

> Ein Vorsprung über zwei Fehlergrenzen erhält die strikte Reihenfolge bei beidseitiger Störung.

*Lean:* `Research.ActionChoice.Controls.robust_preference` · *Geltung:* Beschränkte additive Fehler auf gleicher Skala. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Störungsradien begründen, bevor robuste Wahl behauptet wird.

**KM-1671 · LAW · Drei Prozentpunkte je 400 Takte**

> Die geforderte Senkung entspricht bei gleich langen Reihen mindestens zwölf weniger blockierten Befehlen.

*Lean:* `Research.ActionChoice.Gates.block_threshold` · *Geltung:* Exakte Anteile mit je 400 Takten, ohne Stichprobenintervall. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Rohzählungen neben Differenzen aufbewahren.

**KM-1672 · IMP · Nur seltener handeln**

> 108 statt 120 Blockaden erfüllen die absolute Differenz und 360 von 400 Ausgaben die Aktivitätsgrenze, obwohl der Blockadeanteil je Befehl gleich bleibt.

*Lean:* `Research.ActionChoice.Gates.waits_alone` · *Geltung:* 400 Takte, 360 gegenüber 400 Befehlen. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zusätzlich die Anteile je abgegebenem Befehl vergleichen.

**KM-1673 · NEC · Mindestanteil bei reinem Warteeffekt**

> Bei gleicher bedingter Quote erfordert eine Senkung um zwölf durch höchstens vierzig zusätzliche Pausen einen Anteil blockierter Ausgaben von mindestens drei Zehnteln.

*Lean:* `Research.ActionChoice.Gates.waiting_floor` · *Geltung:* Die Referenz gibt in allen 400 Takten einen Befehl ab. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Reinen Warteeffekt unter diesen Annahmen überprüfen.

**KM-1674 · LAW · Obergrenze erreichbarer Kachelzustände**

> Bei unveränderlichen blockierten Bits sind höchstens 32 Darstellungen der fünf freien Bits möglich.

*Lean:* `Research.ActionChoice.Gates.scene_bound` · *Geltung:* Ein fester Phasenstart, ausschließlich fünf binäre Veränderungen und deterministische Darstellung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein größeres Gewebe hebt die Bildgrenze dieser Phase nicht auf.

**KM-1675 · LAW · Kosten lokaler Erwartungsregister**

> Bei k Kontakten je Motorzelle benötigen Erwartungen und jeweils ein Adaptationswert zusammen k plus eins Werte je Zelle.

*Lean:* `Research.ActionChoice.Scale.regular_registers` · *Geltung:* Die zusätzliche langsame Spur und Verwaltungsdaten sind getrennt zu zählen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Registerkosten und synaptische Kontakte unterscheiden.

**KM-1676 · NEC · Grad bei festem Budget**

> Ein größeres Netz muss bei gleichbleibendem bisher ausgeschöpftem Kontaktbudget wenigstens ein Ziel unter dem alten positiven Regelgrad haben.

*Lean:* `Research.ActionChoice.Scale.fixed_cost` · *Geltung:* Innere gerichtete Kontakte und bisher einheitlicher Grad. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unterschiede in der Gradverteilung ausweisen.

**KM-1677 · NEC · Begrenzte direkte Reichweite**

> Übersteigt die Zahl der Eingangskanäle das Produkt aus Polzahl und Kontaktgrenze, ist wenigstens ein Kanal ohne direkten Kontakt zu diesen Polen.

*Lean:* `Research.ActionChoice.Scale.limited_access` · *Geltung:* Feste endliche Kontaktmengen, indirekte Wege bleiben frei. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mögliche sensorische Ausfälle vor Interpretation der Adaptation prüfen.

**KM-1678 · IMP · Überlappende Kontaktlisten**

> Zwei Listen mit je zwei Kontakten können gemeinsam weniger als vier Adressen erreichen.

*Lean:* `Research.ActionChoice.Scale.same_targets` · *Geltung:* Listen mit gemeinsamen Zielen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontaktzahl und Adressabdeckung getrennt zählen.

**KM-1679 · NEC · Erforderliche Zahl von Takten**

> Bei höchstens einer Kopie pro Takt erfordern k beobachtete Kopien je Kanal mindestens k mal die Zahl der Kanäle an Takten.

*Lean:* `Research.ActionChoice.Scale.exposure_budget` · *Geltung:* Feste Kanalmenge und vollständig beobachtete Kopien. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Versuchszeit muss mit der Zahl erforderlicher Wiederholungen wachsen.

**KM-1680 · NEC · Unversuchte Ausgabe**

> Gibt es mehr Kanäle als verfügbare Takte, fehlt bei höchstens einer Kopie je Takt wenigstens ein Kanal.

*Lean:* `Research.ActionChoice.Scale.untried` · *Geltung:* Eine endliche Sitzung ohne parallele Kopien. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* KM-1679 · *Status:* bewiesen

*NERVA:* Zusätzliche interne Zellen ersetzen keine fehlende Exposition.

**KM-1681 · LAW · Rundung der Dichtevariante**

> Bei der vorgegebenen Kantendichte weicht die realisierte ganzzahlige Sollzahl um weniger als eine halbe Kante ab.

*Lean:* `Research.ActionChoice.Pilot.rounded` · *Geltung:* Innere gerichtete Paare ohne Schleifen, Anteil 64 geteilt durch 65521. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kleine Populationen separat auf ausbleibende Eingänge prüfen.

**KM-1682 · NEC · Ziele ohne inneren Eingang**

> Mindestens die positive Differenz aus innerer Zellzahl und innerer Kontaktzahl hat keinen inneren Eingang.

*Lean:* `Research.ActionChoice.Pilot.no_input` · *Geltung:* Gerichteter Graph über den inneren Zellen, externe Reize separat. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein fehlender innerer Eingang schließt einen direkten Reiz nicht aus.

**KM-1683 · NEC · Feste Kontaktzahl bei 65536 Zellen**

> Bei 65522 inneren Zellen und 15488 inneren Kontakten bleiben mindestens 50034 innere Ziele ohne solchen Eingang.

*Lean:* `Research.ActionChoice.Pilot.fixed_empty` · *Geltung:* Sieben Motor- und sieben Kopiezellen außerhalb des inneren Graphen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1682 · *Status:* bewiesen

*NERVA:* Den Rückgang innerer Reichweite von einer reinen Massenwirkung trennen.

**KM-1684 · NEC · Fester Dichteanteil bei 256 Zellen**

> Bei 242 inneren Zellen und 57 inneren Kontakten bleiben mindestens 185 Ziele ohne solchen Eingang.

*Lean:* `Research.ActionChoice.Pilot.sparse_small` · *Geltung:* Nächstgelegene ganze Kontaktzahl bei Dichte 64 geteilt durch 65521. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1682, KM-1681 · *Status:* bewiesen

*NERVA:* Eine stille Probe bei kleiner Masse kann strukturell bedingt sein.

**KM-1685 · LAW · Geteilter Rezeptorstrom**

> Gleichmäßige Teilung erhält die Summe, erhöht aber die zur Einzelauslösung nötige Gesamtstärke proportional zur Zahl der Kopien.

*Lean:* `Research.ActionChoice.Pilot.split_threshold` · *Geltung:* Direkte additive Anregung ohne weitere Beiträge, positive Zahl von Empfängern. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Pro Zelle ankommende Dosis zusätzlich zur Summe berichten.

**KM-1686 · IMP · Ein geteilter Puls unter der Schwelle**

> Bei mindestens zwei Empfängern liegt jeder gleichmäßige Anteil eines Pulses von höchstens 1,95 unter eins.

*Lean:* `Research.ActionChoice.Pilot.single_pulse_limit` · *Geltung:* Einzelpuls aus Ruhe, Schwelle eins, keine weiteren Beiträge. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Rekurrente Verstärkung bleibt gesondert möglich.

**KM-1687 · LAW · Wiederholung erhöht die Dosis**

> Das ungeteilte Wiederholen eines positiven Stroms auf zwei oder mehr Kopien erhöht die Gesamtdosis auch mit einer Grenze von 16.

*Lean:* `Research.ActionChoice.Pilot.repeat_dose` · *Geltung:* Gleiche lokale Stromstärke jeder gereizten Kopie. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Dosisänderungen und Masse nicht verwechseln.

**KM-1688 · NEC · Drei innere Kontakte zur Auslösung**

> Bei Schwelle mindestens eins, Restanregung strikt unter 0,12 und höchstens 0,44 je Ankunft sind mindestens drei innerlich beitragende Kontakte nötig.

*Lean:* `Research.ActionChoice.Relay.three_contacts` · *Geltung:* Positive Zeitkonstante, nichtnegative Impulsalter, höchstens eine Ankunft je Kontakt im betrachteten Summenmodell. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Direktreize, Kopien und Vorgeschichte vor Anwendung ausschließen oder begrenzen.

**KM-1689 · IMP · Gleichheit an der Restgrenze**

> Bei Restanregung genau 0,12 genügen im Summenmodell zwei gleichzeitige Ankünfte mit jeweils 0,44.

*Lean:* `Research.ActionChoice.Relay.residual_boundary` · *Geltung:* Schwelle eins und keine weitere Dämpfung nach den gemessenen Ankünften. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die strikte Grenze der Restanregung beachten.

**KM-1690 · IMP · Drei Kontakte allein genügen nicht**

> Drei gleichzeitige Eingänge von je 0,3 verfehlen aus Ruhe die Schwelle eins.

*Lean:* `Research.ActionChoice.Relay.three_insufficient` · *Geltung:* Unverzögerte Summation an einer Zelle. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Realisierte Amplituden trotz genügend vieler Kontakte prüfen.

**KM-1691 · LAW · Zahl möglicher Empfänger**

> Braucht jede aktive Zielzelle mindestens drei innere Kontakte, ist die dreifache Zahl solcher Ziele höchstens so groß wie die Zahl innerer Kontakte.

*Lean:* `Research.ActionChoice.Relay.response_cap` · *Geltung:* Pro Ziel gezählte Kontakte und ein fester Prüfzeitpunkt. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Obergrenze ist kein Nachweis funktionaler Erreichbarkeit.

**KM-1692 · IMP · Stille bei höchstens zwei inneren Kontakten**

> Bei maximal zwei Kontakten je innerem Ziel bleibt die Menge ausschließlich über mindestens drei innere Kontakte möglicher Reaktionen leer.

*Lean:* `Research.ActionChoice.Relay.balanced_silence` · *Geltung:* Alle betrachteten Ziele benötigen drei innere Kontakte, etwa unter den Bedingungen des Summenmodells. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Für reale Antworten Resteingänge und direkte Wege kontrollieren.

**KM-1693 · LAW · Schranke durch aktive Tripel**

> Der Anteil von Quellenstichproben mit mindestens drei aktiven Quellen ist höchstens die Zahl der aktiven Tripel mal die Zahl der Stichprobentripel geteilt durch die Zahl möglicher Tripel.

*Lean:* `Research.ActionChoice.Triples.triple_bound` · *Geltung:* Feste aktive Teilmenge, gleichverteilte einfache Stichprobe ohne Zurücklegen, mindestens drei mögliche Quellen und positive Stichprobenzahl für die Quotientenform. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Auswahl nach Beobachtung des Graphen kann die Voraussetzung verletzen.

**KM-1694 · LAW · Positiver Restwert**

> Bei endlichem nichtnegativem Antrieb liegt 1/(1+4s) strikt über null und höchstens bei eins.

*Lean:* `Research.Conditioning.Branch.residual_box` · *Geltung:* Reelle lokale phasische Summe. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Völlige Auslöschung des Restwerts ist kein zulässiger endlicher Idealfall.

**KM-1695 · LAW · Stärkerer Reiz, kleinerer Rest**

> Eine größere nichtnegative phasische Summe liefert einen kleineren Restwert.

*Lean:* `Research.Conditioning.Branch.reversed` · *Geltung:* Gleiche Skalierung beider Summen. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Vergleich trennt keine Reizquellen.

**KM-1696 · LAW · Halber Restwert**

> Der Restwert liegt genau ab Antrieb 1/4 bei höchstens der Hälfte.

*Lean:* `Research.Conditioning.Branch.half_response` · *Geltung:* Gleiche normierte Einheit des lokalen Antriebs. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Stärken der Rezeptorprojektion zusätzlich zu aktiven Orten berichten.

**KM-1697 · LAW · Beschränkte Zweigspuren**

> Eine Aktualisierung mit nichtnegativem Antrieb hält beide Gedächtniswerte im Einheitsintervall.

*Lean:* `Research.Conditioning.Branch.write_box` · *Geltung:* Spuren vorher normiert, Raten 1/2 und 1/8. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Begrenzung ist keine Aussage über spätere Handlungen.

**KM-1698 · LAW · Gemeinsamer Fixpunkt**

> Beide Register bleiben bei einer Beschreibung genau dann unverändert, wenn beide den Restwert treffen.

*Lean:* `Research.Conditioning.Branch.equilibrium` · *Geltung:* Konstanter Rückreiz an einem unveränderten Zweig. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleicher Mittelwert kann noch verschiedene Register verbergen.

**KM-1699 · LAW · Änderung der Hemmstärke**

> Die Änderung der mittleren Hemmung beträgt (5h−4f−l)/16.

*Lean:* `Research.Conditioning.Branch.read_delta` · *Geltung:* Beide Spuren desselben Zweigs, direkt vor und nach dem Schreiben. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den beschriebenen und den später abgerufenen Zweig unterscheiden.

**KM-1700 · LAW · Abnahme trotz unterschiedlicher Spuren**

> Die Hemmung fällt bei einer Beschreibung genau für 5h kleiner als 4f+l.

*Lean:* `Research.Conditioning.Branch.reduction_iff` · *Geltung:* Ein Zweig, keine gleichzeitige Neuzuordnung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G14 Intrinsische Exploration · *Hängt ab von:* KM-1699 · *Status:* bewiesen

*NERVA:* Den Vergleich nicht allein vom alten Mittelwert abhängig machen.

**KM-1701 · LAW · Erste Exposition**

> Aus zwei anfänglich leeren Spuren entsteht bei jeder endlichen nichtnegativen phasischen Summe eine positive Hemmung.

*Lean:* `Research.Conditioning.Branch.from_zero` · *Geltung:* Neuer Zweig erhält tatsächlich eine Kopie. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch eine wirksame Aktion kann Hemmung aufbauen.

**KM-1702 · LAW · Vergleich zweier Rückreize**

> Bei gleichem Vorzustand ergibt die stärkere phasische Summe nach dem Schreiben eine kleinere Hemmung.

*Lean:* `Research.Conditioning.Branch.return_contrast` · *Geltung:* Identischer Zweig und nichtnegative Eingänge. · *Annahmen:* — · *Ziele:* G3 Assoziation, G12 Kausaler Wissenserwerb · *Hängt ab von:* KM-1699, KM-1695 · *Status:* bewiesen

*NERVA:* Vergleich auf Zustandskopien durchführen.

**KM-1703 · LAW · Überlagerte Zeitkonstanten**

> Bei konstanter Rückkehr ist der Mittelwert gleich dem Restwert plus dem Mittel der mit (1/2) hoch n und (7/8) hoch n gedämpften Anfangsdifferenzen.

*Lean:* `Research.Conditioning.Timescales.decomposition` · *Geltung:* n Beschreibungen desselben Zweigs ohne Zwischenpausen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Expositionszahl von verstrichener Modellzeit trennen.

**KM-1704 · LAW · Gemischter Übertrag**

> Der Mittelwert der beiden Abklingfaktoren liegt nach positiver Schrittzahl strikt zwischen den Einzelfaktoren.

*Lean:* `Research.Conditioning.Timescales.two_rates` · *Geltung:* Gleiche Anfangswerte bei Verwendung als einheitlicher Übertrag. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schnelle und langsame Geschichte getrennt rekonstruieren.

**KM-1705 · SUF · Abnehmende Hemmung bei Wiederholung**

> Aus gleichen über dem Zielwert liegenden Anfangsregistern sinkt die Hemmung bei jeder weiteren identischen Rückkehr.

*Lean:* `Research.Conditioning.Timescales.held_reduces` · *Geltung:* Keine Ruhephase oder Feldumschaltung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Startbedingung muss für diesen Monotonievergleich erfüllt sein.

**KM-1706 · LAW · Grenze wiederholter Rückkehr**

> Die mittlere Hemmung nähert sich bei ununterbrochener gleicher Beschreibung dem Restwert an.

*Lean:* `Research.Conditioning.Timescales.asymptote` · *Geltung:* Ein Zweig mit konstantem Antrieb, Grenzwert in reeller Arithmetik. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Stabile lokale Werte ergeben keine Garantie für das gesamte Verhalten.

**KM-1707 · LAW · Ungenutzter Zweig**

> Nach k Takten ohne Beschreibung verbleibt der halbe langsame Wert plus die Hälfte des mit (3/4) hoch k gedämpften schnellen Werts.

*Lean:* `Research.Conditioning.Timescales.pause_formula` · *Geltung:* Lokale Nichtbenutzung bei unverändertem Zweig. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Anderswo darf gleichzeitig gelernt werden.

**KM-1708 · LAW · Resthemmung nach langer Pause**

> Während langer Nichtbenutzung konvergiert die Hemmung gegen den halben alten langsamen Wert.

*Lean:* `Research.Conditioning.Timescales.pause_limit` · *Geltung:* Der langsame Wert wird im gemeinsamen Arm nicht abgeschwächt. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-1707 · *Status:* bewiesen

*NERVA:* Ein gespeicherter Wert muss später noch zugänglich sein.

**KM-1709 · SUF · Spur einer stillen Folge**

> Nach einem einzigen stillen Schreibereignis aus beiden Registern null bleibt die Hemmung während beliebig vieler unbeschriebener Takte bei mindestens 1/16.

*Lean:* `Research.Conditioning.Timescales.persistent_after_failure` · *Geltung:* Fester Zweig und kein Verlust der langsamen Spur. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein stiller Rückreiz ist von einem Takt ohne Kopie zu unterscheiden.

**KM-1710 · IMP · Richtungswechsel nach einer Pause**

> Bei demselben Eingang 1/2 kann die Hemmung aus dem vollen Zustand zunächst fallen und nach zehn unbeschriebenen Takten steigen.

*Lean:* `Research.Conditioning.Timescales.mixed_direction` · *Geltung:* Anfangswerte eins und gleiches Schreibziel. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die zeitliche Vorgeschichte beeinflusst die Richtung.

**KM-1711 · SUF · Lokal geschütztes Intervall**

> Ohne Schreibzugriff auf einen gegebenen Zweig ist dessen Verlauf exakt der lokale Pausenverlauf, auch bei anderen Eingaben und Schreibzielen.

*Lean:* `Research.Conditioning.Context.protected_interval` · *Geltung:* Stabile Kennungen, keine Ersetzung und kein Übersprechen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontrollieren, wie oft andere Kontexte den geschützten Zweig tatsächlich treffen.

**KM-1712 · LAW · Unterschied zur auslaufenden Spur**

> Der Abstand zum Arm mit langsamer Dämpfung beträgt (1−(15/16) hoch k) mal den anfänglichen halben langsamen Wert.

*Lean:* `Research.Conditioning.Context.leak_gap` · *Geltung:* Derselbe Zweig vor dem unbeschriebenen Intervall. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontrolle und Hauptarm bei gleichem Start vergleichen.

**KM-1713 · LAW · Vollständig auslaufende Hemmung**

> Bei zusätzlicher Dämpfung um 1/16 fällt die mittlere Hemmung während langer Nichtbenutzung gegen null.

*Lean:* `Research.Conditioning.Context.leak_limit` · *Geltung:* Schnelle Dämpfung um 1/4 und keine neue Beschreibung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine spätere gute Reaktion kann Wiedererwerb enthalten.

**KM-1714 · LAW · Interferenz bei gemeinsamem Zugriff**

> Bei identischer neuer Folge auf demselben Zweig schrumpfen anfängliche Unterschiede mit den beiden gedämpften Faktoren.

*Lean:* `Research.Conditioning.Context.shared_gap` · *Geltung:* Keine Pausen, gleiche Eingänge und derselbe Zweig. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1703 · *Status:* bewiesen

*NERVA:* Gemeinsame Nutzung kann frühere Unterschiede überschreiben.

**KM-1715 · LAW · Verschwindender Unterschied**

> Zwei anfänglich verschiedene Hemmwerte desselben Zweigs nähern sich unter unbegrenzt wiederholter gleicher Erfahrung einander an.

*Lean:* `Research.Conditioning.Context.merging` · *Geltung:* Konstante neue Folge, reelle Grenzbetrachtung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1706 · *Status:* bewiesen

*NERVA:* Schutz während Nichtbenutzung verhindert keine Interferenz bei Beschreibung.

**KM-1716 · IMP · Unvereinbare Zielwerte**

> Ein einziger Wert kann zwei um mehr als zwei Fehlerradien getrennte Sollwerte nicht zugleich treffen.

*Lean:* `Research.Conditioning.Context.shared_conflict` · *Geltung:* Fest vorgegebene absolute Fehlertoleranz. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kollisionen im Kontextzugriff begrenzen mögliche Unterscheidung.

**KM-1717 · IMP · Speicher ohne Zugriff**

> Ein voller Zweig kann erhalten sein, während der Abruf eines anderen Zweigs null liefert.

*Lean:* `Research.Conditioning.Context.lost_access` · *Geltung:* Zwei auslesbare Zweige mit verschiedenen Zuständen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wechsel der Gewinnerkennung und Überschreibung getrennt prüfen.

**KM-1718 · LAW · Ähnlichkeit im gleichen Kontext**

> Bei 64 gemeinsamen hellen Orten und höchstens sieben Markierungen erreicht die Kosinusähnlichkeit mindestens 64/71.

*Lean:* `Research.Conditioning.Tonic.same_lower` · *Geltung:* Ein gemeinsamer positiver Pegel je Muster, Markierungen zwischen null und diesem Pegel. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Darstellung kann Wiedererkennung bereits ermöglichen.

**KM-1719 · LAW · Ähnlichkeit fremder Kontexte**

> Bei disjunkten Gruppen aus je 64 hellen Orten und sieben Markierungen bleibt die Ähnlichkeit höchstens 7/64.

*Lean:* `Research.Conditioning.Tonic.other_upper` · *Geltung:* Dunkle übrige Kontextstellen und normierte Kosinusauslese. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Abstand ist bei anderen Hintergründen neu zu bestimmen.

**KM-1720 · LAW · Vorgegebene Trennbarkeit**

> Die Schwelle 0,85 trennt die reduzierten Kontextgruppen genau.

*Lean:* `Research.Conditioning.Tonic.fixed_threshold` · *Geltung:* Annahmen der beiden geometrischen Schranken. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1718, KM-1719 · *Status:* bewiesen

*NERVA:* Kein alleiniger Beleg für erlernte Kategorien.

**KM-1721 · SUF · Stabilität des Feldes bei gleicher Gruppe**

> Eine positiv skalierte Mischung aus altem Feld und neuem Bild derselben Gruppe im Verhältnis sieben zu eins bleibt gegenüber allen Proben dieser Familie trennbar.

*Lean:* `Research.Conditioning.Tonic.stable_reuse` · *Geltung:* Die beiden Muster liegen im selben reduzierten Kegel. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* KM-1718, KM-1719 · *Status:* bewiesen

*NERVA:* Abweichende Vektoren oder Feldwechsel gesondert untersuchen.

**KM-1722 · SUF · Fehlerreserve am Kontextvergleich**

> Ein absoluter Fehler bis 0,05 beim berechneten Kosinus ändert die Schwellenentscheidung in der reduzierten Familie nicht.

*Lean:* `Research.Conditioning.Tonic.small_error` · *Geltung:* Die Abweichung vom idealen Vergleich ist beschränkt. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-1718, KM-1719 · *Status:* bewiesen

*NERVA:* Diese Prämisse muss für konkrete numerische Rechnungen geprüft werden.

**KM-1723 · LAW · Gemeinsame positive Grundhelligkeit**

> Der Kosinus zweier getrennt positiv skalierter Vektoren aus dem Intervall m bis M ist mindestens 2mM/(m²+M²).

*Lean:* `Research.Conditioning.Offset.cone_bound` · *Geltung:* Alle unskalierten Komponenten liegen im selben positiven Intervall, endliche nichtleere Eingabe. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die globale Helligkeit kann Unterschiede im lokalen Muster verdecken.

**KM-1724 · SUF · Helles Raster erzwingt Nähe**

> Bei Komponenten von 165 bis 255 liegt die Ähnlichkeit nach getrennter Skalierung strikt über 0,9.

*Lean:* `Research.Conditioning.Offset.bright` · *Geltung:* Nichtleere Vektoren im hellen Intervallmodell. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1723 · *Status:* bewiesen

*NERVA:* Die Schwelle 0,85 kann in diesem Modell kein weiteres Feld erzwingen.

**KM-1725 · LAW · Schwelle der Intervallschranke**

> Bei positiver ganzzahliger Grundhelligkeit und Zuschlag bis 90 erreicht die allgemeine Untergrenze ab 114 den Wert 0,85.

*Lean:* `Research.Conditioning.Offset.intensity_cutoff` · *Geltung:* Intervallschranke aller zulässigen Muster. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Dies legt keinen beobachteten Übergang der speziellen Kachelserie fest.

**KM-1726 · LAW · Scharfe Kosinusgrenze**

> Zwei vertauschte Komponenten mit den beiden Extremwerten erreichen die Intervallschranke.

*Lean:* `Research.Conditioning.Offset.sharp` · *Geltung:* Positives endliches Intervall, zwei Komponenten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ohne weitere Annahmen über die Geometrie ist eine strengere allgemeine Untergrenze unmöglich.

**KM-1727 · SUF · Gemeinsame Richtung bei Mischung**

> Zwei Einheitsvektoren mit Skalarprodukt mindestens τ gegen eine Prüfgröße halten diese Grenze bei jeder definierten normierten nichtnegativen Mischung ein.

*Lean:* `Research.Conditioning.Mixture.preserves` · *Geltung:* τ nichtnegativ, Mischung von null verschieden. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage betrifft dieselbe Prüfgröße vor und nach der Mischung.

**KM-1728 · SUF · Unveränderte Mindestähnlichkeit**

> Die normierte Aktualisierung sieben zu eins hält eine positive Skalarproduktgrenze zur festen Probe für beliebig viele Schritte.

*Lean:* `Research.Conditioning.Mixture.repeated` · *Geltung:* Start und jede eingemischte Einheitsrichtung erfüllen die Grenze. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* KM-1727 · *Status:* bewiesen

*NERVA:* Eine kleine Auswahl an Endbildern beschränkt nicht alle Zwischenbilder.

**KM-1729 · IMP · Neuheit trotz zunehmender Hemmung**

> Bei f=0, l=1 und s=1/2 ist die gemessene Neuheit positiv und zugleich nimmt die mittlere Hemmung zu.

*Lean:* `Research.Conditioning.Motor.opposite_sign` · *Geltung:* Vorwertvergleich gegen den Rest, anschließende Aktualisierung verschiedener Zeitskalen. · *Annahmen:* — · *Ziele:* G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Messwert der Neuheit und Vorzeichen der Hemmänderung getrennt ausweisen.

**KM-1730 · LAW · Zusatzstrom im begrenzten Modell**

> Der Strom liegt bei den angegebenen Koeffizienten zwischen minus 3,12 und 0,65.

*Lean:* `Research.Conditioning.Motor.envelope` · *Geltung:* Fluktuation bis 0,4 im Betrag, Adaptation im Intervall null bis vier, übrige Faktoren normiert. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage betrifft einen Zusatzbeitrag vor der neuronalen Reaktion.

**KM-1731 · SUF · Hemmung oberhalb 0,325**

> Bei ausgewählter Hemmung über 0,325 ist der Zusatzstrom unter den modellierten Obergrenzen strikt negativ.

*Lean:* `Research.Conditioning.Motor.guaranteed_negative` · *Geltung:* Fluktuation höchstens 0,4, nichtnegative Ermüdung und normierte positive Anteile. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein negativer Beitrag kann mit einem weiter aktiven Motor vereinbar sein.

**KM-1732 · LAW · Getauschter Abruf**

> Beim Wechsel des gelesenen Werts von H zu K ändert sich der Strom um 2(H−K).

*Lean:* `Research.Conditioning.Motor.substituted_read` · *Geltung:* Alle übrigen Strombeiträge bleiben gleich. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nur den tonischen Abruf eines identischen Vorzustands vertauschen.

**KM-1733 · LAW · Nebenreiz am Blockwechsel**

> Ein zeitgleicher zusätzlicher positiver Antrieb senkt die nach dem Schreiben erreichte Hemmung gegenüber demselben eigenen Effekt ohne Zusatzreiz.

*Lean:* `Research.Conditioning.Motor.boundary_contamination` · *Geltung:* Additive Beiträge zur lokalen phasischen Summe. · *Annahmen:* — · *Ziele:* G3 Assoziation, G12 Kausaler Wissenserwerb · *Hängt ab von:* KM-1702 · *Status:* bewiesen

*NERVA:* Hintergrundwechsel am letzten Rücklauf einer Phase ausweisen.

**KM-1734 · IMP · Unbestimmte Wirkungsquelle**

> Aus dem Restwert einer Summe allein lässt sich der positive Eigenanteil nicht immer feststellen.

*Lean:* `Research.Conditioning.Motor.no_source_test` · *Geltung:* Beliebige nichtnegative eigene und äußere Beiträge. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eigenwirkung durch getrennte Intervention prüfen.

**KM-1735 · LAW · Gleicher Zustand erzwingt Wiederholung**

> Die periodische Fortsetzung beginnt bei einer Übereinstimmung des vollständigen Zustands nach positivem Abstand.

*Lean:* `Research.Conditioning.Recurrence.loop_iff` · *Geltung:* Autonomer deterministischer Übergang. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Alle Spuren, Nachrichten und Zustände der Umwelt mitberücksichtigen.

**KM-1736 · LAW · Wiederkehr im endlichen Zustand**

> Unter den ersten N+1 Zuständen eines autonomen deterministischen Systems mit N Zuständen beginnt eine periodische Wiederholung.

*Lean:* `Research.Conditioning.Recurrence.finite_return` · *Geltung:* Endlicher gemeinsamer Zustand, keine äußere Änderung des Übergangs. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* KM-1735 · *Status:* bewiesen

*NERVA:* Die Anzahl der Neuronen allein bestimmt N nicht.

**KM-1737 · LAW · Ausgabewiederholung**

> Ein periodischer vollständiger Zustand erzeugt unter derselben Beobachtung eine periodische Ausgabe.

*Lean:* `Research.Conditioning.Recurrence.visible_repeat` · *Geltung:* Unveränderte Auslese, Periode nicht notwendig minimal. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ausgabezyklen sind schwächere Befunde als Zustandszyklen.

**KM-1738 · SUF · Umkehr bei injektiver Auslese**

> Eine periodische injektive Beobachtung belegt die Periodizität des vollständigen Zustands.

*Lean:* `Research.Conditioning.Recurrence.visible_complete` · *Geltung:* Deterministische Entwicklung und verlustfreie Abbildung des Zustands. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* KM-1735 · *Status:* bewiesen

*NERVA:* Ein einzelner Motorbefehl erfüllt diese Voraussetzung gewöhnlich nicht.

**KM-1739 · IMP · Beliebig späte Schleifenauflösung**

> Ein autonomer Verlauf kann bis zu jeder vorgegebenen endlichen Grenze dieselbe beobachtbare Antwort zeigen und unmittelbar danach wechseln.

*Lean:* `Research.Conditioning.Recurrence.late_exit` · *Geltung:* Verdeckter Zähler mit Schwellenbeobachtung. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Endliche Wiederholung belegt keine dauerhafte Falle.

**KM-1740 · IMP · Konstante Ausgabe bei alternierendem Zustand**

> Ein autonomer binärer Zustand kann mit jeder Änderung dieselbe Beobachtung ergeben.

*Lean:* `Research.Conditioning.Recurrence.hidden_rotation` · *Geltung:* Nichtinjektive Auslese. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ausgabestille und innere Stille getrennt prüfen.

**KM-1741 · SUF · Rückkehr zur alten Bahn**

> Nach einem Eingriff genügt das erneute Erreichen eines alten vollständigen Zustands für die Wiederkehr der alten Zukunft ab dort.

*Lean:* `Research.Conditioning.Recurrence.rejoin` · *Geltung:* Nach dem Eingriff wieder derselbe deterministische Übergang. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine kurzfristige Abweichung kann sich wieder auflösen.

**KM-1742 · IMP · Nur vorübergehende Unterbrechung**

> Verschiedene Anfangszustände können schon ab dem nächsten Schritt identische Folgen haben.

*Lean:* `Research.Conditioning.Recurrence.temporary_escape` · *Geltung:* Zwei Zustände mit gemeinsamer Folge. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Dauer eines Ausbruchs nach der Intervention messen.

**KM-1743 · NEC · Ressourcengrenze für Wiederholung**

> Bei einem Rückgang um mindestens δ je Wiederholung und nichtnegativem Endstand erfordern n Wiederholungen mindestens nδ Startvorrat.

*Lean:* `Research.Conditioning.Recurrence.repetition_cost` · *Geltung:* Ein positiver konstanter Mindestverbrauch ist für eine endliche Zeitgrenze nötig. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Abklingende Hemmung hat nicht automatisch einen Mindestanstieg.

**KM-1744 · LAW · Endlicher Wechsel der Rangfolge**

> Eine wiederholte Wahl mit festen Rivalen gerät genau dann irgendwann in strikten Nachteil, wenn der Vorsprung unter dem Produkt aus Hemmfaktor und Restwert liegt.

*Lean:* `Research.Conditioning.Competition.release_iff` · *Geltung:* Unveränderte Zuordnung, konstanter Eingang, leere Anfangsspuren, nichtnegative Hemmstärke. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die bedingte Schranke beschreibt keinen tatsächlichen Spikewettbewerb.

**KM-1745 · IMP · Am Grenzwert kein endlicher Nachteil**

> Entspricht der anfängliche Vorsprung genau dem asymptotischen Hemmwert, bleibt er bei positiver Hemmverstärkung in jedem endlichen Schritt positiv.

*Lean:* `Research.Conditioning.Competition.no_release_at_limit` · *Geltung:* Konstante wiederholte Anregung im Vergleichsmodell. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleichheit an der Grenzfläche separat behandeln.

**KM-1746 · IMP · Ein Wechsel kann Warten bedeuten**

> Nach einer Hemmung kann der bisherige Spitzenwert hinter den Rivalen fallen, während beide Werte negativ sind.

*Lean:* `Research.Conditioning.Competition.waiting_instead` · *Geltung:* Null als feste Schwelle zur Abgabe eines Befehls. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ausbleibende und ersetzte Handlungen unterscheiden.

**KM-1747 · LAW · Gemeinsame Hemmung**

> Ein gleicher subtraktiver Beitrag bei beiden Alternativen ändert die strikte Rangfolge nicht.

*Lean:* `Research.Conditioning.Competition.incentive_cancels` · *Geltung:* Additive Beiträge im selben Auslesefenster. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die gemeinsame Schwelle kann trotzdem anders überschritten werden.

**KM-1748 · SUF · Abdeckung trotz begrenzter Schwankung**

> Bei striktem Vorsprung aller unbesuchten Alternativen über besuchte um mehr als zwei Fehlerradien erreicht die Maximalauswahl vollständige Abdeckung.

*Lean:* `Research.Conditioning.Competition.coverage_margin` · *Geltung:* Endliche Menge, Maximierung und punktweise Störschranke, Vorsprung bis zur Abdeckung. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Versuchsdiagnose liefert keine solche Priorität als Lernsignal.

**KM-1749 · LAW · Obergrenze in einem Zyklus**

> Nach Beginn einer Wiederholung der Länge p können beliebig viele weitere Schritte höchstens p unterschiedliche Ausgaben liefern.

*Lean:* `Research.Conditioning.Explore.coverage_ceiling` · *Geltung:* Deterministische Ausgabefolge mit nachgewiesener Periode. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vor dem Zyklus bereits besuchte Zustände zählen getrennt.

**KM-1750 · IMP · Keine direkte Wiederholung und doch ein Zyklus**

> Eine Folge mit Änderungen bei jedem Schritt kann dauerhaft zwischen zwei Werten wechseln und einen dritten nie erreichen.

*Lean:* `Research.Conditioning.Explore.alternating_trap` · *Geltung:* Drei mögliche Ausgaben und deterministische Alternation. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nur die unmittelbare Wiederholungsquote zu messen genügt nicht.

**KM-1751 · IMP · Verschiedene Befehle mit gleicher Wirkung**

> Alle Befehle einer binären Ausgabe können erreicht werden, obwohl nur eine Wirkung vorkommt.

*Lean:* `Research.Conditioning.Explore.outcome_collapse` · *Geltung:* Nichtinjektive Umweltreaktion. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Realisierte Funktionen und ausgegebene Befehle getrennt zählen.

**KM-1752 · SUF · Abdeckung durch Fortschritt in Blöcken**

> Ist je Block der Länge k bis zur Abdeckung wenigstens ein neuer Ausgang vorhanden, reichen k mal die Zahl der möglichen Ausgänge an Schritten.

*Lean:* `Research.Conditioning.Explore.blocks_cover` · *Geltung:* Feste endliche beobachtete Ergebnismenge. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Hypothese über das Verhalten, kein Antrieb aus einem globalen Besuchsregister.

**KM-1753 · IMP · Abdeckung ohne Wiedergebrauch**

> Ein Verlauf kann beide binären Alternativen besuchen und danach eine davon nie wieder verwenden.

*Lean:* `Research.Conditioning.Explore.forgotten_after_coverage` · *Geltung:* Kumulative Besuchsmenge. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Frühere Nutzung ersetzt keinen Erhaltstest.

**KM-1754 · IMP · Gleiche Einzelverteilung trotz unterschiedlicher Abdeckung**

> Zwei Familien können je Zeitpunkt beide Ausgänge gleich häufig liefern, obwohl nur eine Familie je Sitzung beide nutzt.

*Lean:* `Research.Conditioning.Explore.marginal_trap` · *Geltung:* Zwei gleich gewichtete Anfangsfälle. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Über die Zeit zusammenhängende Folgen auswerten.

**KM-1755 · LAW · Höchstens die Hälfte bei gleichen Häufigkeiten**

> Bei gleicher Häufigkeit jedes Befehls in A und B und komplementären Wirkungen gelingen höchstens so viele Takte wie die Länge einer Hälfte.

*Lean:* `Research.Conditioning.Evidence.unchanged_histogram` · *Geltung:* Zwei gleich lange Teile, höchstens eine Ausgabe je Takt. · *Annahmen:* — · *Ziele:* G3 Assoziation, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Höhere Anteile erfordern Unterschiede der Verteilung zwischen den Kontexten.

**KM-1756 · IMP · Zeitplan statt Kontextkopplung**

> Ein reiner Taktzähler kann bei exakt wechselnden Phasen immer die erfolgreiche binäre Ausgabe liefern.

*Lean:* `Research.Conditioning.Evidence.phase_only` · *Geltung:* Beobachtermodell mit bekannter Blocklänge. · *Annahmen:* — · *Ziele:* G3 Assoziation, G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Blocklängen variieren und Abrufbilder bei identischer Vorgeschichte vertauschen.

**KM-1757 · LAW · Fünf Prozentpunkte in der Rückkehrphase**

> Bei 240 Takten verlangt ein Unterschied von mindestens fünf Prozentpunkten mindestens zwölf zusätzliche wirksame Ausgaben.

*Lean:* `Research.Conditioning.Evidence.tick_gate` · *Geltung:* Gleiche Nenner und exakte Anteile. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Intervallprüfung ist ein weiterer Auswertungsschritt.

**KM-1758 · IMP · Erneute Leistung trotz Zwischenverlust**

> Zwei Verläufe können vor und nach einer Zwischenphase dieselben Ergebnisse haben, obwohl sich die mittleren Ergebnisse unterscheiden.

*Lean:* `Research.Conditioning.Evidence.carried_or_relearned` · *Geltung:* Drei Testzeitpunkte mit binären Urteilen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wiedererwerb und ununterbrochenen Erhalt getrennt untersuchen.

**KM-1759 · IMP · Vorteil durch einen einzelnen Start**

> Eine zusätzliche Funktion im Mittel über vier Paare ist bereits mit nur einem verbesserten Start möglich.

*Lean:* `Research.Conditioning.Evidence.single_outlier` · *Geltung:* Vier Paare mit ganzzahligen Funktionszahlen. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mittlere Änderung und Anzahl positiver Paare gemeinsam berichten.

**KM-1760 · IMP · Mehrheit ohne positiven Mittelwert**

> Drei von vier verbesserten Starts können mit einer kleineren Gesamtzahl erreichter Funktionen einhergehen.

*Lean:* `Research.Conditioning.Evidence.many_small_wins` · *Geltung:* Ein einzelner Verlust überwiegt drei kleine Gewinne. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Richtungshäufigkeit allein belegt keinen mittleren Gewinn.

**KM-1761 · IMP · Zu wenige Plätze**

> Unterhalb der notwendigen Kontaktzahl je Empfänger ist die Menge der entsprechend belegten Ziele leer.

*Lean:* `Research.Conditioning.Allocation.impossible` · *Geltung:* Gleiche obere Grenze des Eingangsgrads für alle betrachteten Ziele. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unveränderte Wege zu anderen Zielen bleiben möglich.

**KM-1762 · NEC · Obere Belegungsgrenze**

> Bei m aktiven Quellen mit je d Kontakten können höchstens das Minimum aus Zielzahl und abgerundetem md/t Empfänger mindestens t Kontakte erhalten.

*Lean:* `Research.Conditioning.Allocation.packed_limit` · *Geltung:* Alle übertragenen Inzidenzen werden einmal gezählt, t positiv. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke zählt mögliche Empfänger vor der Prüfung tatsächlicher Aktivität.

**KM-1763 · SUF · Erzwungene Mehrfachbelegung**

> Bei k Plätzen je Ziel und Schwelle t kann der Überschuss über t−1 Kontakte je Ziel nur mit weiteren mindestens t-fach belegten Zielen verteilt werden.

*Lean:* `Research.Conditioning.Allocation.forced_targets` · *Geltung:* Positive Schwelle bis k, feste gesamte Kontaktsumme. Aufgerundete Grenze im Satz. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unabhängig von der räumlichen Verteilung wird die Mindestzahl erzwungen.

**KM-1764 · IMP · Gleiche Gesamtdosis und andere Koinzidenzzahl**

> Acht Kontakte an vier Zielen können null oder zwei dreifach belegte Ziele liefern.

*Lean:* `Research.Conditioning.Allocation.same_dose` · *Geltung:* Höchstens vier Kontakte je Ziel. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Verteilung ergänzt das reine Kontaktbudget.

**KM-1765 · NEC · Volle Kachel**

> Aus 16 mal 16 übertragenen Kontakten entstehen höchstens 85 dreifach belegte Ziele.

*Lean:* `Research.Conditioning.Allocation.full_tile` · *Geltung:* 16 aktive Quellen mit je 16 Kontakten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1762 · *Status:* bewiesen

*NERVA:* Die tatsächliche Zahl hängt von der Verdrahtung ab.

**KM-1766 · NEC · Verdeckte Kachel**

> Aus zwölf mal 16 übertragenen Kontakten entstehen höchstens 64 dreifach belegte Ziele.

*Lean:* `Research.Conditioning.Allocation.partial_tile` · *Geltung:* Zwölf aktive Quellen mit je 16 Kontakten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1762 · *Status:* bewiesen

*NERVA:* Die rechnerische Obergrenze ist kein Erfolgsmaß.

**KM-1767 · LAW · Gewichtete regionale Rekrutierung**

> Die mit Zugehörigkeiten gewichtete Aktivität bleibt zwischen null und der zugeordneten Masse.

*Lean:* `Research.Conditioning.Regions.recruitment` · *Geltung:* Normierte Zellaktivitäten und nichtnegative regionale Gewichte. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei Spitzenzählungen mit mehreren Spikes muss zuerst die passende Einheit feststehen.

**KM-1768 · LAW · Bilanz eingehender Kontakte**

> Die Summe der gerichteten Übergangsmassen aller Quellen in ein Feld entspricht der gewichteten Zahl dort endender Kontakte.

*Lean:* `Research.Conditioning.Regions.arrivals` · *Geltung:* Zugehörigkeitsgewichte an jeder Quelle summieren sich zu eins. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Überlappungen dürfen die Gesamtleistung nicht künstlich vervielfachen.

**KM-1769 · LAW · Vergleich regionaler Dichten**

> Zwei Dichten stehen in derselben Ordnung wie die jeweiligen Massen multipliziert mit dem anderen Volumen.

*Lean:* `Research.Conditioning.Regions.density_growth` · *Geltung:* Beide messbaren Bezugsvolumina positiv und in gleicher Einheit. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Masse und Volumen separat ausweisen.

**KM-1770 · LAW · Massegewichtete mittlere Eingänge**

> Die Summe der Produkte aus regionaler Masse und zugehörigem Eingangsgrad ergibt die gesamte Kontaktzahl.

*Lean:* `Research.Conditioning.Regions.weighted_degree` · *Geltung:* Normierte Partition mit positiver Masse jeder einbezogenen Region. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Regionale Mittelwerte erst nach Gewichtung zusammenfassen.

**KM-1771 · NEC · Gemeinsamer regionaler Deckel**

> Wenn jedes Feld höchstens d eingehende Kontakte je Masseneinheit hat, liegen insgesamt höchstens d mal die Zellzahl an Kontakten vor.

*Lean:* `Research.Conditioning.Regions.regional_ceiling` · *Geltung:* Normierte fraktionale Partition, alle Kontakte werden erfasst. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Andere Verteilung schafft keine zusätzliche Gesamtmasse.

**KM-1772 · IMP · Gleiche Regionalbilanz verschiedener Muster**

> Vertauschte Aktivität zweier Zellen kann in allen überlappenden Feldern dieselbe Bilanz erzeugen.

*Lean:* `Research.Conditioning.Regions.indistinct` · *Geltung:* Zwei vollständig symmetrische Zugehörigkeitsprofile. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Spezialisierung an Zellidentitäten und Eingriffen prüfen.

**KM-1773 · LAW · Gemeinsame Zusatzlast**

> Gleiche Zuwächse auf Erregung und Hemmung lassen den skalaren Saldo gleich.

*Lean:* `Research.Conditioning.Balance.common_drive` · *Geltung:* Additive Auswertung im selben Intervall. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Steigende Kosten sind bei unverändertem Saldo möglich.

**KM-1774 · LAW · Verdichtung bei überwiegender Hemmung**

> Liegt die Bilanz unter der Schwelle und ist die Hemmung mindestens so groß wie die Erregung, hilft gemeinsames Verstärken nicht zur Aktivierung.

*Lean:* `Research.Conditioning.Balance.dilution` · *Geltung:* Beide Summen werden mit demselben Faktor von mindestens eins skaliert. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Andere Leitungszeiten oder Anteile verändern die Annahmen.

**KM-1775 · IMP · Zeitlich verschobene Hemmung**

> Erregung und Hemmung derselben Gesamtmenge können bei zeitlicher Trennung anders über die Schwelle wirken als bei gemeinsamer Auswertung.

*Lean:* `Research.Conditioning.Balance.phase_counterexample` · *Geltung:* Zwei getrennte Messfenster, direkte Schwelle eins. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitpunkt der Beiträge zusätzlich zum Saldo vergleichen.

**KM-1776 · SUF · Aktivitätsgrenze einer Vergleichsfolge**

> Eine affine obere Schranke hält die Aktivität unter einer Obergrenze, wenn sie diese Obergrenze nicht erhöht.

*Lean:* `Research.Conditioning.Balance.activity_box` · *Geltung:* Nichtnegativer Verstärkungsfaktor, zulässiger Start und lokale Vergleichsungleichung in jedem Schritt. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Ungleichung muss für die betrachtete Dynamik gesondert begründet werden.

**KM-1777 · IMP · Dauerwechsel im beschränkten Intervall**

> Eine beschränkte Folge kann trotz genauer deterministischer Vorschrift in jedem Schritt wechseln.

*Lean:* `Research.Conditioning.Balance.clamped_oscillator` · *Geltung:* Spiegelung zwischen null und eins. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beschränktheit allein garantiert keinen Fixpunkt.

**KM-1778 · LAW · Erhaltene regionale Kosten**

> Die Summe der regionalen Kosten ergibt die Gesamtkosten aus Zellen, eingehenden Kontakten und Aktivität.

*Lean:* `Research.Conditioning.Resources.total` · *Geltung:* Normierte Zugehörigkeiten, gleiche lineare Kostenkoeffizienten in gemeinsamer Einheit. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Regionale Doppelzählung vermeiden.

**KM-1779 · LAW · Leistbare Aktivität**

> Nach Abzug der Zell- und Kontakterhaltung ergibt der Rest geteilt durch den positiven Aktivitätspreis die Obergrenze der Aktivität.

*Lean:* `Research.Conditioning.Resources.maximum_activity` · *Geltung:* Linearer Energiebedarf im einzelnen Messintervall. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein negativer Rest bedeutet fehlende Grunddeckung.

**KM-1780 · LAW · Volumen und Ressourcen**

> Bei gegebener Dichte, mittlerem Grad und Aktivität je Zelle entspricht der Bedarf dem Produkt aus Volumen, Dichte und Kosten je Zelle.

*Lean:* `Research.Conditioning.Resources.volume_budget` · *Geltung:* Proportionales Referenzmodell ohne zusätzliche Raumkosten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Formel dient der Versuchsplanung und ist keine biologische Allometrie.

**KM-1781 · NEC · Kumulative Aktivitätsgrenze**

> Bei konstanter Erhaltung begrenzt Startvorrat plus Zufluss abzüglich Erhaltung die bezahlbare Aktivität über viele Takte.

*Lean:* `Research.Conditioning.Resources.activity_horizon` · *Geltung:* Positiver Aktivitätspreis, lokaler Speicher mit Kappung und tatsächlich gedeckte Kosten. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verworfener Zufluss kann die nutzbare Grenze verkleinern.

**KM-1782 · SUF · Dauerhaft bezahlbares konstantes Profil**

> Ein konstanter Verbrauch innerhalb von Speicherkapazität und Erneuerung lässt ein konstantes zulässiges Speicherprofil zu.

*Lean:* `Research.Conditioning.Resources.sustainable` · *Geltung:* Nichtnegative Kosten und Erneuerung vor der Bezahlung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Dies ist ein Existenzsatz für die Ressourcenbuchhaltung.

**KM-1783 · LAW · Spur im Eingangsintervall**

> Die lokale Hintergrundspur bleibt im gemeinsamen Intervall aus Startwert und Eingängen.

*Lean:* `Research.Perception.SensoryAdaptation.trace_interval` · *Geltung:* Lernrate im abgeschlossenen Intervall von null bis eins, beliebige zeitliche Eingänge. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die reduzierte Regel hält den Wertebereich ohne Kappung ein.

**KM-1784 · LAW · Vorzeichenbehaftetes Residuum**

> Bei Eingängen und Spurstart zwischen null und eins liegt das Residuum zwischen minus eins und eins.

*Lean:* `Research.Perception.SensoryAdaptation.signed_residual_bounds` · *Geltung:* Lokale Aktualisierung mit einer Rate zwischen null und eins. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Rezeptorsignale können Hellerwerden und Dunklerwerden getrennt übertragen.

**KM-1785 · LAW · Residuum unter stationärem Reiz**

> Bei konstantem Reiz wird das Residuum nach n Takten mit (1−α)^n skaliert.

*Lean:* `Research.Perception.SensoryAdaptation.constant_residual` · *Geltung:* Exakte reelle Arithmetik und konstante lokale Lernrate. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Reine zeitliche Adaptation kann dauerhaft sichtbare Objekte leise machen.

**KM-1786 · LAW · Konstanter Grundpegel**

> Eine gleiche additive Verschiebung von Eingangsgeschichte und Startspur ändert das Residuum nicht.

*Lean:* `Research.Perception.SensoryAdaptation.residual_fixed_shift` · *Geltung:* Fester Offset, keine Kappung oder Rundung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Satz unterscheidet einen gemeinsamen Startpegel von einem späteren Helligkeitssprung.

**KM-1787 · LAW · Lokaler Kontrast bei globalem Offset**

> Ein räumlich gleichförmiger additiver Offset ändert die Differenz zu gleichkanaligen Nachbarn nicht.

*Lean:* `Research.Perception.SensoryAdaptation.contrast_add_constant` · *Geltung:* Gegebene endliche Nachbarschaft und additive Helligkeit im Rechenmodell. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der absolute RGB-Kanal kann den sonst verlorenen Grundpegel weitergeben.

**KM-1788 · LAW · Räumlich zentrierte Verlaufsspur**

> Die räumliche Kombination bleibt unter beliebig zeitlich wechselndem gemeinsamem Offset invariant.

*Lean:* `Research.Perception.SensoryAdaptation.readout_common_history` · *Geltung:* Gleiche Lernrate je Rezeptor und gemeinsame additive Verschiebung der Startspuren. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Räumliche Zentrierung vor der Zusammenführung verhindert den gemeinsamen temporalen Sprung.

**KM-1789 · LAW · Ruhender Kontrast**

> Bei stationärem Bild und damit initialisierter Spur entspricht die Kombination dem räumlichen Kontrast.

*Lean:* `Research.Perception.SensoryAdaptation.readout_persistent_spatial` · *Geltung:* Statischer Eingang und passende Startspur. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unterschiede zu den Nachbarn bleiben nach zeitlicher Adaptation darstellbar.

**KM-1790 · LAW · Verschiedene Lernraten**

> Auch unter einem identischen Reiz kann die Differenz zweier Residuen proportional zur Differenz ihrer Lernraten sein.

*Lean:* `Research.Perception.SensoryAdaptation.unequal_rates_one_step` · *Geltung:* Zwei Spuren starten bei null, danach ein identischer Reiz. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Variable Lernraten verdienen eine eigene Kontrolle auf künstliche Kontraste.

**KM-1791 · LAW · Verwechslung bei Feldmittelung**

> Die Vertauschung zweier abgetasteter Eingänge erhält ihren gemeinsamen Mittelwert.

*Lean:* `Research.Perception.SensoryAdaptation.mean2_swap` · *Geltung:* Ein gleichgewichtetes Rezeptorfeld mit zwei Abtastwerten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ungleichheit auf Pixelebene kann in der Rezeptorschicht verschwinden.

**KM-1792 · LAW · Gemeinsame Trennschwelle**

> Eine Schwelle trennt genau dann alle gemessenen Eigen- und Fremdwerte, wenn der kleinste Eigenwert über dem größten Fremdwert liegt.

*Lean:* `Research.Perception.SensoryAdaptation.common_threshold_iff` · *Geltung:* Endliche Messmenge zusammengefasst durch zwei erreichte Extremwerte und strikte Ablehnung von Fremdwerten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die nachträgliche Prüfung einer Schwelle an vorhandenen Bildern ersetzt keinen Test auf neuen Aufnahmen.

**KM-1888 · LAW · Alphabet, beobachtete Codes und Ausgaben**

> Die Zahl deterministischer Ausgaben ist durch die tatsächlich beobachteten Eingangscodes begrenzt, deren Zahl wiederum höchstens die Größe ihres Alphabets erreicht.

*Lean:* `Research.Scaling.CapacityAudit.readout_bound` · *Geltung:* Ein festes endliches Fallinventar, feste Codierung und feste Auslese. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ausgangsgröße und nominelle Alphabetgröße können als getrennte Obergrenzen erfasst werden.

**KM-1889 · LAW · Zusammenfall beobachteter Codes**

> Die Zahl beobachteter Codes fällt bei einer Auslese genau dann strikt, wenn zwei verschiedene bereits realisierte Codes dieselbe Ausgabe ergeben.

*Lean:* `Research.Scaling.CapacityAudit.strict_loss_iff` · *Geltung:* Deterministische Auslese und endliches Fallinventar. Die Kollision muss im realisierten Codebereich auftreten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1888 · *Status:* bewiesen

*NERVA:* Die Unterschiede zwischen Sensor-, Relay- und Ausgabecodes können stufenweise überprüft werden.

**KM-1890 · IMP · Deterministische Ergänzungen schaffen keine neuen Codes**

> Ein angehängter konstanter oder vollständig aus dem Code berechneter Kanal verändert die Zahl beobachteter Codes nicht.

*Lean:* `Research.Scaling.CapacityAudit.append_determined` · *Geltung:* Der ursprüngliche Code bleibt vollständig erhalten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1889 · *Status:* bewiesen

*NERVA:* Kopien und daueraktive Zusatzkanäle können die gemessene Aktivität ohne neue Unterscheidungen erhöhen.

**KM-1891 · LAW · Vollständige Adressierung im direkten Kontaktprotokoll**

> Die direkte Übertragung aller binären Eingänge über getrennte Kontaktwerte ist genau dann injektiv, wenn jede Rezeptoradresse durch mindestens einen Kontakt vertreten ist.

*Lean:* `Research.Scaling.CapacityAudit.addresses_exactly` · *Geltung:* Synapsen protokollieren jeweils einen Quellwert. Schwellen, Gewichte und Aggregation werden erst in nachgelagerten Funktionen berücksichtigt. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine vollständige Adressliste erlaubt den Vergleich der direkten Abdeckung vor Effekten der dynamischen Weiterleitung.

**KM-1892 · IMP · Unadressierte Rezeptoren bei zu wenigen Kontakten**

> Weniger getrennt protokollierte Kontakte als binäre Rezeptoradressen verhindern die verlustfreie Unterscheidung des vollständigen Rohalphabets.

*Lean:* `Research.Scaling.CapacityAudit.missing_at_fixed_degree` · *Geltung:* Einstufige Übertragung über feste Kontakte und einen Leser dieses Kontaktprotokolls. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1891 · *Status:* bewiesen

*NERVA:* Abdeckung durch zeitlich wechselnde Kontakte braucht eine eigene Multiplex-Rechnung.

**KM-1893 · LAW · Robuste Dekodierung über Störmengen**

> Ein überall auf den zugelassenen Störmengen korrekter Dekoder existiert genau dann, wenn überlappende Mengen nur dieselbe Zielklasse betreffen.

*Lean:* `Research.Scaling.CapacityAudit.decoder_iff` · *Geltung:* Nichtleere Zielmenge und beliebige explizit zugelassene Beobachtungsmengen je Fall. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Robustheit ist bezogen auf die Störannahmen und die gewünschte Klassifizierung messbar.

**KM-1894 · NEC · Dekodierbare Klassen brauchen verschiedene Codes**

> Bei korrekter Dekodierung kann die Zahl verschiedener Zielklassen die Zahl beobachteter Referenzcodes nicht übersteigen.

*Lean:* `Research.Scaling.CapacityAudit.decoder_code_bound` · *Geltung:* Alle ausgewählten Referenzcodes gehören zur zugelassenen Beobachtungsmenge ihres Falls. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-1888, KM-1893 · *Status:* bewiesen

*NERVA:* Beobachtete Codezahl ist eine Obergrenze für die robust unterscheidbaren Zielklassen.

**KM-1895 · NEC · Nutzbare Ausgabeprofile bei festem Start**

> Bei gleichem Anfangszustand kann die Zahl verschiedener nachgelagerter Ausgabeprofile die Zahl beobachteter Codes nicht übersteigen.

*Lean:* `Research.Scaling.CapacityAudit.continuation_bound` · *Geltung:* Die Fortsetzung erhält bei variierenden Fällen nur den Code als variierenden Eingang. Es sind mehrere feste Prüfungen je Code zulässig. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* KM-1888 · *Status:* bewiesen

*NERVA:* Eine externe Auslese kann Information nachweisen, die ein vorhandener Pfad beim Abruf zusammenfallen lässt.

**KM-1896 · SUF · Existenz eines robusten Hamming-Dekoders**

> Sind alle Codewörter verschiedener Fälle weiter als den doppelten zulässigen Fehlerradius voneinander entfernt, existiert ein überall auf den Störkugeln korrekter Dekoder.

*Lean:* `Research.Scaling.CapacityAudit.hamming_decoder` · *Geltung:* Nichtleere endliche Fallmenge, binäre Codes und Hamming-Fehler. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-1893 · *Status:* bewiesen

*NERVA:* Die Radiusgarantie gilt für Bitfehler. Zeitverschiebungen brauchen eine explizite Kodierung und eigene Störmengen.

**KM-1897 · IMP · Rekrutierung und Codezahl bei gleichem Kontaktbudget**

> Zwei gradgleiche Netze können im selben Test eine oder zwei verschiedene Antworten liefern. Absenken der Schwelle kann im kollabierten Netz alle Zielzellen aktivieren, während die Codezahl unverändert bleibt.

*Lean:* `Research.Scaling.CapacityAudit.matched_budgets_different_codes` · *Geltung:* Explizite LR-0089-Volleys und Schwellwerte bei vier Quellen, vier Zielen sowie acht gerichteten Kontakten je Vergleich. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zell- und Kontaktbudgets, Rekrutierung und Trennung sind getrennte Messgrößen.

**KM-1898 · IMP · Zeitaggregation entfernt unterscheidbare Codes**

> Spikezählung verringert die beobachtete Codezahl im vollständigen binären Raster aus zwei Zeitabschnitten für eine Zelle strikt.

*Lean:* `Research.Scaling.CapacityAudit.time_aggregation_loses_codes` · *Geltung:* Einzeiliges Zwei-Zeitfenster-Raster mit beobachteter Anzahl pro Raster. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1889 · *Status:* bewiesen

*NERVA:* Aggregierte Antworten können zeitliche Unterschiede verdecken.

**KM-1899 · IMP · Gleiche Aktionskopien bei verschiedenen Wirkungsursachen**

> Ein Test auf dem beobachteten Paar aus ausgeführter Handlung und Ergebnis kann kausale Wirkungen nicht in allen Welten identifizieren. Der Kontext kann sowohl die Handlung als auch die Beobachtung bestimmen.

*Lean:* `Research.ActionChoice.ActionCopy.no_observational_effect_test` · *Geltung:* Binärer Kontext, binäre Handlung und binäre Wirkung. Beobachtet wird in jedem Kontext die Handlung mit demselben Bit. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine gepaarte Intervention ändert die ausgeführte Handlung bei gleichem Kontext.

**KM-1900 · LAW · Robuster Zeitabstand von Aktionskopie und Wirkung**

> Bei unabhängig begrenzten Zeitfehlern liegt die Wirkung unter allen zugelassenen Fehlern im lokalen Fenster, wenn und nur wenn beide nominellen Fensterränder mindestens die Summe der beiden Fehlerbudgets abdecken.

*Lean:* `Research.ActionChoice.ActionCopy.robust_window_iff` · *Geltung:* Ganzzahlige Zeitstempel, geschlossenes Zeitfenster und unabhängig symmetrisch beschränkte Zeitfehler. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Bedingung lässt sich mit lokalen Ankunftszeiten und kontrolliert verschobener Aktionskopie prüfen.

**KM-1901 · LAW · Umkehr der erworbenen Wirkungsvorliebe**

> Ein Tausch der beiden Wirkungskanäle bei gleich gehaltenen Ankunftszeiten kehrt die Änderung ihrer Gewichtsdifferenz gegenüber dem Anfangswert exakt um.

*Lean:* `Research.ActionChoice.ActionCopy.flipped_effect_drift` · *Geltung:* Additives, unbeschränktes Paarmodell mit identischem Zeitkern, aufgelöster Paarbildung und zwei Wirkungskanälen. · *Annahmen:* — · *Ziele:* G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Umkehrkontrolle vergleicht dieselben Startgewichte und beobachtet zusätzlich die tatsächlich entstandenen lokalen Paarabstände.

**KM-1902 · LAW · Erhalt der Präferenz bei zeitlich gepaarten Wirkungen**

> Jede Paarung im Block erhält eine zweite Paarung mit vertauschtem Wirkungskanal und gleichem Ankunftsabstand. Die anfängliche Gewichtsdifferenz bleibt je Handlung erhalten.

*Lean:* `Research.ActionChoice.ActionCopy.crossed_effect_preserves_preference` · *Geltung:* Additives, unbeschränktes Paarmodell mit identischem Zeitkern, aufgelöster Paarbildung und zwei Wirkungskanälen. · *Annahmen:* — · *Ziele:* G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitlich unausgewogene Wirkungspaarungen können trotz gleicher Häufigkeiten eine gelernte Präferenz erzeugen.

**KM-1903 · NEC · Laufzeiten, Motorvorlauf und Rivalenquorum**

> Frische Hemmung kann im Laufzeitmodell bis zum Rivalenquorum eintreffen, wenn und nur wenn die Summe der beiden Laufzeiten höchstens dem Vorlauf des auslösenden Motor-Spikes zuzüglich des Abstands der Quoren entspricht.

*Lean:* `Research.ActionChoice.MotorRace.quorum_deadline_iff` · *Geltung:* Ganzzahlige Zeitstempel und ein gerichteter Pfad mit zwei synaptischen Laufzeituntergrenzen. Die zeitliche Möglichkeit setzt keine tatsächliche Entladung des Inhibitors voraus. · *Annahmen:* — · *Ziele:* G0 Stabilität, G14 Intrinsische Exploration · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Quorumabstand allein bestimmt nicht, ob die aktuelle Gegenhemmung eintreffen kann.

**KM-1904 · SUF · Subthreshold-Einzelankunft bei ruhender Hemmzelle**

> Eine einzelne erregende Ankunft unterhalb der festen relativen Schwelle bleibt unterhalb der Schwelle, wenn der passive Erhaltungsfaktor höchstens eins ist.

*Lean:* `Research.ActionChoice.MotorRace.single_passive_pulse_quiet` · *Geltung:* Skala relativ zum Ruhepotential. Ein erregender Impuls mit passiver Integration und fester Schwelle. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Puls von 0,58 aus Ruhe erfordert bei Schwelle 1,0 zusätzliche Erregung. Bei Schwelle 0,55 reicht dieselbe Einzelankunft.

**KM-1905 · LAW · Exakte Umkehr einer gerichteten Reizdifferenz**

> Bei gemeinsamem mittlerem Zustand ist die nachfolgende signierte Differenz genau dann die additive Inverse der vorherigen Differenz, wenn ihre äußeren Endpunkte denselben Code haben.

*Lean:* `Research.ActionChoice.DirectedReturn.projected_return_iff` · *Geltung:* Exakt ausgerichtete vollständige Differenzen in einer additiven kommutativen Gruppe. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine ausgerichtete exakte Vorhersage kann die Rückkehr zum vorherigen beobachteten Code kennzeichnen. Zustandsgleichheit erfordert eine injektive Abbildung.

**KM-1906 · IMP · Projektionskollision bei sensorischer Rückkehr**

> Eine Projektion auf die erste von zwei ganzzahligen Koordinaten kann eine exakte Inverse der vorherigen Differenz liefern, obwohl der Endpunkt verschieden ist.

*Lean:* `Research.ActionChoice.DirectedReturn.projected_return_collision` · *Geltung:* Konkrete Zustandsfolge in zwei Dimensionen mit einem unbeobachteten Freiheitsgrad. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Rückkehrtest auf Rezeptorcodes kann Veränderungen in einem vom Encoder entfernten Merkmal übersehen.

**KM-1907 · LAW · Wechselschwelle bei selektiver Hemmung**

> Die Alternative gewinnt streng, wenn und nur wenn sie trotz Mithemmung die Schwelle erreicht und die Bremsdifferenz ihren ursprünglichen Antriebsrückstand übersteigt.

*Lean:* `Research.ActionChoice.OpponentArbitration.switch_iff` · *Geltung:* Zwei Kandidaten mit skalaren Antrieben, additiven Abzügen und gemeinsamer Schwelle zu einem gewählten Vergleichszeitpunkt. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine gezielte Bremse setzt für eine neue Wahl eine weiterhin verfügbare Alternative voraus.

**KM-1908 · SUF · Wiederverfügbarkeit nach geometrischem Abklingen**

> Bei konstanten Antrieben, positiver Schwellen- und Rangreserve sowie geometrisch abklingender einmaliger Bremse gewinnt der ursprüngliche Anführer ab einem endlichen Schritt in jedem weiteren Vergleich wieder streng.

*Lean:* `Research.ActionChoice.OpponentArbitration.eventually_recovers` · *Geltung:* Zwei Kandidaten mit konstanter Schwelle und konstanter Fortsetzung des nicht gebremsten Antriebs. Die Bremse wird in der Zwischenzeit nicht erneut ausgelöst. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine vorübergehende Unterdrückung kann die Wahl ändern und zugleich die spätere Rückkehr ermöglichen, sofern der Rückweg genügend Antriebsreserve behält.

**KM-1909 · IMP · Mehrdeutigkeit additiv zusammengeführter Vorhersagen**

> Summierte Codes eines passenden und eines nicht passenden Kandidaten bleiben beim Tausch der Quellen gleich. Aus der Summe allein kann keine deterministische Zuordnung für beide Fälle den passenden Kandidaten wählen.

*Lean:* `Research.ActionChoice.OpponentArbitration.merged_forecasts_cannot_attribute` · *Geltung:* Zwei simultane Vorhersagen in einer additiven kommutativen Gruppe und eine Beobachtung ausschließlich ihrer Summe. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zuordnung einer Bremse zum richtigen Kandidaten benötigt ein beobachtbares Unterscheidungsmerkmal der jeweiligen Vorhersagequelle.

**KM-1910 · LAW · Tiefenordnung aus kalibrierter Querparallaxe**

> Bei gemeinsamer positiver Brennweite und seitlicher Bewegung nach rechts ist die signierte Verschiebung des horizontalen Bildpunkts genau dann kleiner, wenn dessen axiale Tiefe kleiner ist.

*Lean:* `Research.Perception.MonocularParallax.depth_order` · *Geltung:* Lochkamera mit fester Blickrichtung, ruhende Punkte bei positiver Tiefe und exakt zugeordnete Projektionskoordinaten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine kontrollierte Eigenbewegung liefert unter diesen Bedingungen eine unterscheidbare geometrische Referenz für die relative Tiefe.

**KM-1911 · NEC · Verhältnis von Bewegung und Tiefe**

> Bei bekannter gleicher Brennweite ungleich null stimmen zwei signierte Bildverschiebungen genau dann überein, wenn ihre Verhältnisse von Basislänge zu Tiefe gleich sind.

*Lean:* `Research.Perception.MonocularParallax.unknown_baseline` · *Geltung:* Kalibrierte horizontale Projektion und Translation, physisch interpretiert bei positiver Tiefe. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Absolute Tiefenmessung aus dieser Verschiebung benötigt eine kalibrierte Bewegungsstrecke oder eine weitere Information zur Skala.

**KM-1912 · IMP · Unveränderte Bildpunkte bei vertauschter Tiefe**

> Zwei Szenen mit vertauschter Tiefenordnung können dieselben beiden punktweisen Projektionen in einer festen Kamera liefern.

*Lean:* `Research.Perception.MonocularParallax.same_image_depth_swap` · *Geltung:* Konkretes Lochkamerabeispiel mit zwei Bildpunktkoordinaten. Weitere Bildhinweise wie bekannte Objektgröße bleiben außerhalb des Modells. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Einzelbildvergleich auf Grundlage bloßer Bildpunktlagen kann die Tiefenordnung nicht allgemein festlegen.

**KM-1913 · LAW · Tiefenunabhängige orthografische Verschiebung**

> Bei fester Orientierung ist die orthografische Verschiebung auf der horizontalen Achse das negative Produkt aus Auslesemaßstab und Querbewegung und unabhängig von der Tiefe.

*Lean:* `Research.Perception.MonocularParallax.orthographic_shift` · *Geltung:* Orthografische horizontale Punktprojektion bei reiner Querbewegung und unveränderter Sichtbarkeit. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein orthografischer Vergleich kann tiefenabhängige Bildverschiebung von gleichförmiger Verschiebung trennen.

**KM-1914 · LAW · Äquivarianz sichtbarer retinaler Versatzpaare**

> Eine gemeinsame Translation der beiden Eingaben und des Suchankers erhält für denselben Versatz die Anzahl exakter Treffer, sofern alle getesteten Endpunkte an beiden Ankerpositionen im Sichtfenster liegen.

*Lean:* `Research.Perception.RetinalOffset.joint_visible_score` · *Geltung:* Endliches Suchfeld mit kanalgleichen lokalen Vergleichen auf einem additiven Gitter. Der Sichtbarkeitsnachweis betrifft beide Bilder. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Referenz trennt räumlichen Transfer an sichtbaren Orten von Informationsverlust am Bildrand.

**KM-1915 · SUF · Eindeutiger Volltreffer in der Versatzsuche**

> Wenn der beobachtete Ausschnitt über den möglichen Versätzen injektiv ist, bestimmt ein vollständiger Trefferwert höchstens einen Versatz.

*Lean:* `Research.Perception.RetinalOffset.unique_perfect` · *Geltung:* Exakte Vergleiche an den gemeinsamen Stichproben eines endlichen Suchfeldes. Die Aussage verwendet die gesamte beobachtete Stichprobenfolge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwei gleich gute unvollständige Treffer können getrennte Kandidaten bleiben. Kartenweite Merkmalsinformation kann zusätzliche Eindeutigkeit liefern.

**KM-1916 · IMP · Mehrdeutige Versätze in einer zyklischen Textur**

> Eine zyklische Textur auf vier Orten mit Periode zwei liefert bei den verschiedenen Versätzen null und zwei jeweils vier exakte Treffer.

*Lean:* `Research.Perception.RetinalOffset.cyclic_ambiguity` · *Geltung:* Konkrete vierstellige zyklische Vergleichsdomäne mit einem Kanal und vollständig sichtbarer Textur. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wiederkehrende Strukturen können auch beim Vergleich des ganzen verfügbaren Feldes eine eindeutige Bewegungszuordnung verhindern.

**KM-1917 · IMP · Gleiche Ausschnitte trotz verschiedener Translation**

> Zwei Translationen einer einzelnen Marke sind als vollständige Modelleingabe verschieden. Nach dem Zuschnitt auf dasselbe zusammenhängende Sichtfenster liefern sie dieselbe Beobachtung.

*Lean:* `Research.Perception.RetinalOffset.crop_collision` · *Geltung:* Ganzzahliges Gitter, zusammenhängendes endliches Fenster und ein sichtbarer Grundwert innerhalb des Fensters. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei Bewegung an einem Sichtfeldrand kann der unterscheidende Träger aus beiden Beobachtungen verschwinden.

**KM-1918 · LAW · Stummer Richtungsvergleich bei gleichen Zeitbildern**

> Bei zwei gleichen Eingabebildern stimmen die Trefferbits beider lokalen Paarorientierungen überein. Nach gegenseitiger Unterdrückung bleiben beide Richtungsbits aus.

*Lean:* `Research.Perception.RetinalOffset.stationary_silence` · *Geltung:* Idealisierter lokaler Vergleich zweier exakt beobachteter Zeitbilder mit Unterdrückung bei reziprokem Treffer. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der reduzierte Vergleich liefert für eine unveränderte Eingabe eine prüfbare Nullbedingung.

**KM-1919 · IMP · Mehrdeutige horizontale Bildbewegung bei unbekannter Kamerabewegung**

> Für eine positive Drehung im vorderen Tangenschart lässt sich bei einem vorgegebenen positiven Querweg eine positive Tiefe wählen, die beide horizontalen Bildkoordinaten erklärt.

*Lean:* `Research.Perception.YawAmbiguity.yaw_as_translation` · *Geltung:* Normierte horizontale Lochkamerakoordinaten eines sichtbar zugeordneten Punkts. Die Kameraorientierung und die räumliche Szene dürfen sich zwischen den Erklärungen unterscheiden. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Richtung der horizontalen Wirkung allein kann die Kamerabewegung und die metrische Tiefe nicht gleichzeitig bestimmen.

**KM-1920 · IMP · Doppelte Bildverschiebung bei gleicher Tiefe**

> Zwei gleich tiefe Punkte können bei reiner Drehung Verschiebungen im Betragsverhältnis zwei zeigen. Eine Querbewegung mit zwei verschieden tiefen Punkten liefert dieselben Anfangs- und Endkoordinaten.

*Lean:* `Research.Perception.YawAmbiguity.mixed_speed_counterexample` · *Geltung:* Konkrete Lochkamerakonstruktion bei horizontaler normierter Aperturhalbbreite 5/4. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwei korrekt erkannte horizontale Geschwindigkeitsbereiche belegen für sich allein keine unterschiedlichen Tiefen.

**KM-1921 · IMP · Identische Vorgeschichte an verschiedenen Kameragrenzen**

> Zwei benachbarte obere Grenzen lassen eine Folge erfolgreicher Rechtsaktionen bis zur niedrigeren Grenze gleich aussehen. Erst die nächste identische Aktion unterscheidet die Welten.

*Lean:* `Research.ActionChoice.CameraEndpoint.hidden_limit_prefix` · *Geltung:* Deterministische diskrete Kamerastellungen mit einer festen Grenze je Welt und demselben Start und derselben beobachteten Bewegung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch ein erfolgreicher endlicher Aktionsverlauf kann die Wirksamkeit der nächsten Wiederholung offenlassen.

**KM-1922 · SUF · Quittierter Stillstand an der verborgenen Grenze**

> Eine erhaltene Beobachtung derselben Stellung nach der Rechtsaktion belegt die obere Grenze, sofern ein erlaubter nächster Schritt im Beobachtungscode unterscheidbar wäre.

*Lean:* `Research.ActionChoice.CameraEndpoint.confirmed_limit` · *Geltung:* Diskretes Modell mit fester oberer Grenze. Die Rückmeldung stammt aus der tatsächlich ausgeführten Aktion. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine verlässliche Rückmeldung nach eigener Aktion kann eine zuvor verborgene Grenze identifizieren.

**KM-1923 · SUF · Neuer Zustand nach endlicher Folge einer Alternative**

> Vom oberen Anschlag erreicht eine ausreichend lange Folge ausführbarer Linksaktionen eine neue Stellung, wenn zuvor alle besuchten Stellungen auf oder oberhalb einer positiven unteren Schranke lagen.

*Lean:* `Research.ActionChoice.CameraEndpoint.turn_reaches_new` · *Geltung:* Diskrete Kameralinie, feste Übergänge, bekannte Schranke der tatsächlich besuchten Stellungen und eine ausgeführte Folge von Linksaktionen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Wirkung eines Aktionswechsels auf Abdeckung hängt von der verfügbaren Pfadlänge und der Vorgeschichte ab.

**KM-1924 · LAW · Mindestverzögerung für die alternative Motorwahl**

> Ein ausschließlich verzögerter früherer Anführer hat den nötigen Rückstand genau dann, wenn seine Verzögerung mindestens der Basisdifferenz zuzüglich des Entscheidungsvorsprungs entspricht.

*Lean:* `Research.ActionChoice.RecencyLatency.least_delay` · *Geltung:* Paarvergleich mit ganzzahligen Zeitstempeln. Beide benötigten Quoren müssen tatsächlich vorhanden sein, um die Rangordnung im Fenster zu beurteilen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine relative Zeitänderung lässt sich unabhängig von ausbleibender Rekrutierung messen.

**KM-1925 · SUF · Endliche Schranke für wiederholte motorische Dominanz**

> Bei positiver Verzögerungszunahme pro Bestätigung, hinreichender Obergrenze und einem verfügbaren anderen Kandidaten gewinnt dieser den Paarvergleich nach einer endlichen Zahl von Bestätigungen.

*Lean:* `Research.ActionChoice.RecencyLatency.recency_switch` · *Geltung:* Fester Kontext, begrenzter Basisabstand, begrenzte Eigenverzögerung des anderen Quorums und positive Leaddifferenz im beobachteten Fenster. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine lokal akkumulierte Verzögerung kann feste Prioritätsunterschiede mit einer messbaren oberen Schranke überwinden.

**KM-1926 · IMP · Räumliche Zweierschleife trotz Wechsel der Motorwahl**

> Abwechselnde Wahl der beiden senkrechten Kamerabewegungen kann in einem zweidimensionalen Gesichtsfeld auf zwei Positionen beschränkt bleiben.

*Lean:* `Research.ActionChoice.RecencyLatency.vertical_pose_cycle` · *Geltung:* Konkrete Bewegungsfolge in einer deterministischen 5×5-Kameraebene. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Abwechslung zwischen genutzten Anschlüssen bestimmt nicht allein die räumliche Abdeckung.

**KM-1927 · LAW · Grenze kontextabhängiger Hemmungsunterschiede**

> Der Betrag des Unterschieds zweier additiver Hemmungswerte ist höchstens die Zahl der nur einseitig aktiven Kontakte mal ihrer Betragsobergrenze.

*Lean:* `Research.ActionChoice.RecencySupport.gap_le_exclusive` · *Geltung:* Derselbe Motorpfad, fester Gewichtszustand und additive Beiträge gleich starker Aktivierung pro Kontakt. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Viel gemeinsam aktive Evidenz belegt keine feine Kontexttrennung an diesem Motorpfad.

**KM-1928 · IMP · Gemeinsamer Abzug unterhalb des benötigten Signalabstands**

> Kein gemeinsamer Abzug ermöglicht robuste Schwellentrennung, wenn zwei Fehleramplituden die maximal mögliche Differenz aus exklusiven Kontakten erreichen oder überschreiten.

*Lean:* `Research.ActionChoice.RecencySupport.no_robust_cut_below_gap` · *Geltung:* Additiver Rezeptorfenster-Vergleich desselben Motorpfads mit unabhängigen, betragsbeschränkten Störungen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1927 · *Status:* bewiesen

*NERVA:* Überlappende Codes benötigen zusätzliche unterscheidbare lokale Evidenz, sobald die verbleibende Marge zu klein ist.

**KM-1929 · SUF · Selektive Freigabe nach Subtraktion gemeinsamer Aktivität**

> Wenn gemeinsame Hemmung zuvor beide Kontexte sperrt und die exklusiven Beiträge die robusten Schwellmargen erfüllen, öffnet das Entfernen der gemeinsamen Hemmung genau den weniger hemmenden Kontext.

*Lean:* `Research.ActionChoice.RecencySupport.cancellation_restores_cut` · *Geltung:* Feste Hemmschwelle eines reduzierten frühen Motorwegs. Beide Kontexte teilen Gewichte, Auswertungsfenster und sonstigen Antrieb. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein geeigneter lokaler Abzug lässt einen vorhandenen Kontextabstand an der Schwelle wirksam werden.

**KM-1930 · IMP · Kollision zweier sparsamer Aktivierungen bei additiver Projektion**

> In einem Feld aus hundert Merkmalen können zwei verschiedene Einzelaktivierungen dieselbe Summe an einen Motorpfad liefern.

*Lean:* `Research.ActionChoice.RecencySupport.sparse_pressure_collision` · *Geltung:* Konkretes endliches Beispiel mit einheitlichen Gewichten und einem skalaren additiven Kanal. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Sparsame unterscheidbare Aktivierungen erfordern am jeweiligen Empfänger eine Projektion, die ihren Unterschied erhält.

**KM-1931 · LAW · Tiefenordnung aus Verschiebungsbeträgen beider Querbewegungsrichtungen**

> Bei gleicher positiver Brennweite und gemeinsamer lateraler Bewegung ungleich null hat genau der nähere Punkt den größeren horizontalen Verschiebungsbetrag.

*Lean:* `Research.Perception.SymmetricParallax.absolute_shift_order` · *Geltung:* Lochkamera mit fester Blickrichtung, ruhende sichtbar zugeordnete Punkte, positive axiale Tiefen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein neuronaler Vergleich von Verschiebungsbeträgen kann unter den Modellannahmen dieselbe Tiefenordnung für linke und rechte Eigenbewegung nutzen.

**KM-1932 · LAW · Relatives Tiefenverhältnis aus beidseitiger Querparallaxe**

> Das Verhältnis zweier Disparitäten zwischen denselben äußeren Kamerapositionen ist das inverse Verhältnis der axialen Tiefen.

*Lean:* `Research.Perception.SymmetricParallax.relative_depth` · *Geltung:* Gemeinsame positive Brennweite und von null verschiedene seitliche Basis. Positive Tiefe und feste Orientierung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein geometrisch verwertbarer Disparitätsquotient kann relative Tiefe ohne metrische Kalibrierung der gemeinsamen Weglänge liefern.

**KM-1933 · IMP · Gemeinsame Skalierung erhält die äußeren Ansichten**

> Eine positive gemeinsame Skalierung von Szene und lateraler Kamerabasis erhält beide horizontalen Projektionen.

*Lean:* `Research.Perception.SymmetricParallax.symmetric_views_scale` · *Geltung:* Horizontale Punktprojektionen einer Lochkamera mit festgehaltener Orientierung. Die physische Auslegung verlangt sichtbar zugeordnete Punkte vor der Kamera. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Aus den horizontalen Bildlagen bleiben absolute Tiefen ohne äußeren Längenmaßstab mehrdeutig.

**KM-1934 · IMP · Tiefenmehrdeutigkeit in beiden Richtungen reiner Kameradrehung**

> Bei einem sichtbaren Anfangsstrahl bleiben das Mittelbild und die beiden durch entgegengesetzte reine Drehungen erzeugten horizontalen Bildlagen beim Wechsel der positiven axialen Tiefe gleich.

*Lean:* `Research.Perception.SymmetricParallax.yawSweep_depth_independent` · *Geltung:* Festes optisches Zentrum, gültige vordere Tangenscharts, horizontale Apertur und beobachtbarer Punkt in beiden Drehrichtungen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Auswertung beobachteter Kameradrehungen erfordert zusätzliche Hinweise, bevor aus dieser Bildbewegung Tiefenordnung abgeleitet wird.

**KM-1935 · LAW · Gleiche symmetrische Drehdisparität an gespiegelten Bildlagen**

> Die Differenz der horizontalen Projektionen bei zwei entgegengesetzten reinen Drehungen ist für spiegelbildliche Anfangsstrahlen gleich.

*Lean:* `Research.Perception.SymmetricParallax.yaw_mirror_disparity` · *Geltung:* Normierte horizontale Lochkamerakoordinaten bei festem optischem Zentrum. Die physische Auslegung verlangt gültige Projektionen beider Strahlen in beiden Drehrichtungen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine symmetrische Drehkontrolle prüft, ob die beobachtete Differenz spezifisch zur seitlichen Eigenbewegung gehört.

**KM-1936 · SUF · Robuste Disparitätsordnung bei vier fehlerbehafteten Bildkoordinaten**

> Die Disparitätsreihenfolge bleibt erhalten, wenn der wahre Vorsprung größer als das Vierfache der gemeinsamen absoluten Fehlerobergrenze jeder der vier Koordinaten ist.

*Lean:* `Research.Perception.SymmetricParallax.measured_order` · *Geltung:* Zwei zugeordnete horizontale Disparitäten. Deterministische Einzelfehler mit gemeinsamer Betragsobergrenze, ohne statistische Fehlerannahmen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine experimentelle Tiefenentscheidung braucht eine Separationsmarge, die die Unsicherheit der visuellen Zuordnung übersteigt.

**KM-1937 · LAW · Exakte Binärzählung bei unterscheidbaren Ankunftsfenstern**

> Die Zahl binärer Beobachtungen ist genau dann gleich der Zahl eingehender Ereignisse, wenn deren Zuordnung zu den gezählten Fenstern auf der Ereignismenge injektiv ist.

*Lean:* `Research.Perception.ArrivalBins.exact_count_iff` · *Geltung:* Endliche Ereignismenge, je eine Beobachtung pro belegtem Schlüssel aus Empfänger und Zeitfenster. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Gleichheit der Zahl erregender Kontakte garantiert bei mehrfach belegten Fenstern keine gleich große beobachtete Spikezahl.

**KM-1938 · SUF · Lokale Staffelung erhält die Zahl eingehender Ereignisse**

> Wenn sich die Ankunftsfenster der Ereignisse an jedem einzelnen Empfänger unterscheiden, stimmt die Gesamtzahl belegter Empfänger-Zeit-Paare mit der Ereigniszahl überein.

*Lean:* `Research.Perception.ArrivalBins.local_slots_preserve_count` · *Geltung:* Binäres Zählmodell. Verschiedene Empfänger dürfen ihre Ankunftsfenster zeitlich teilen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-1937 · *Status:* bewiesen

*NERVA:* Ein zeitlicher Versuchsaufbau kann die Zählung lokal erhalten, ohne alle Ankünfte im gesamten Gewebe zeitlich zu trennen.

**KM-1939 · LAW · Simultane Ankunft erhält nur die Zahl belegter Empfänger**

> Liegen alle Ankünfte im selben Zeitfenster, entspricht die Zahl beobachteter Spikes der Anzahl verschiedener Empfänger mit mindestens einem eingehenden Ereignis.

*Lean:* `Research.Perception.ArrivalBins.simultaneous_receivers` · *Geltung:* Endliche Menge, ein binärer Wert pro Empfänger und Fenster. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleichzeitige Eingänge können unter dem Zählmodell Aktivität weitergeben und dabei die lokalen Ankunftszahlen verwerfen.

**KM-1940 · SUF · Erhalt der Ordnung schneller Anteile**

> Werden an zwei Orten die jeweiligen Verhältnisse schneller und langsamer Ereignisse erhalten, bleibt die Ordnung der schnellen Anteile erhalten.

*Lean:* `Research.Perception.ArrivalBins.preserved_share_order` · *Geltung:* Positive Eingangs- und Ausgangsgesamtzahlen. Erhalt der Verhältnisse als Gleichheit der Kreuzprodukte, auch bei leerem langsamem Kanal. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Übertragung kann relative Bewegungsinformation erhalten, obwohl die absoluten Ereigniszahlen skaliert werden.

**KM-1941 · IMP · Zählgleichstand nach simultaner Ankunft beider Geschwindigkeiten**

> Die Eingangspaare drei zu eins und eins zu drei ergeben unter getrennten Fenstern schnelle Anteile drei Viertel und ein Viertel. Unter simultaner Ankunft ergeben beide ein Halb.

*Lean:* `Research.Perception.ArrivalBins.simultaneous_order_collision` · *Geltung:* Konkretes Zählbeispiel mit je einem Empfänger pro Geschwindigkeit und Ort und einem binären Spike pro belegtem Fenster. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein nachgelagerter Zählvergleich kann trotz Aktivität an beiden Orten die zuvor unterscheidbare Bewegungsreihenfolge verlieren.

**KM-1942 · LAW · Lücken zwischen abgeschlossenen lokalen Beobachtungen**

> Beliebig viele eingefügte unbekannte Ausgänge zwischen zwei Teilfolgen ändern die additive Bilanz aus Bestätigungen und beobachteten Widersprüchen nicht.

*Lean:* `Research.ActionChoice.AbsentEvidence.insert_missing` · *Geltung:* Zwei einander ausschließende positive Signale, fehlende Beobachtung, konstante Schritte und abgeschlossene Aktualisierungen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein unbekannter Ausgang kann in dieser Regel ohne zusätzlichen Gewichtsabzug verbucht werden.

**KM-1943 · LAW · Preis einer fehlenden Bestätigung**

> Die Abwertung auch unbekannter Ausgänge mindert die additive Bilanz um genau das Produkt aus Abzug und Zahl der unbekannten Ausgänge.

*Lean:* `Research.ActionChoice.AbsentEvidence.penalty_gap` · *Geltung:* Dieselben endlichen Anzahlen, reelle Schritte ohne Begrenzung oder gewichtsabhängige Dämpfung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Unterschied lässt sich pro Kontakt berechnen, wenn unbekannte und widersprechende Beobachtungen getrennt gezählt werden.

**KM-1944 · LAW · Strikter Vorzeichenwechsel der additiven Lernbilanz**

> Die Bilanz wechselt von positiv zu negativ genau dann, wenn der Zuwachs strikt zwischen dem Abzug für Widersprüche und dem Abzug für sämtliche fehlenden Bestätigungen liegt.

*Lean:* `Research.ActionChoice.AbsentEvidence.sign_reversal_iff` · *Geltung:* Bereits abgeschlossene Aktualisierungen mit gleicher Schrittweite je Bestätigung bzw. Abwertung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Vorzeichenwechsel begründet eine kontrollierte Prüfung des Umgangs mit unbekannten Ausgängen.

**KM-1945 · IMP · Einzeln bestätigte Wege können gemeinsam die Schwelle erreichen**

> Bei vier abwechselnden Bestätigungen zweier Alternativen erreichen beide Gewichte nach reiner Verstärkung die Schwelle. Mit Abzug bei beobachtetem Widerspruch bleiben in diesem Beispiel beide darunter.

*Lean:* `Research.ActionChoice.AbsentEvidence.alternating_both_ready` · *Geltung:* Zwei Alternativen, additive Bilanz ab 0,005, Schritte +0,030 und −0,022, Schwelle 0,050. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Auslassen jeder Abwertung garantiert keine eindeutige Wegauswahl.

**KM-1946 · LAW · Paarweise Aufhebung gleichzeitig eintreffender Beiträge**

> Erregende und hemmende Beiträge gleicher Stärke mit paarweise gleichen Ankunftszeiten und gleicher zeitlicher Gewichtung heben sich in der passiven Differenz am Stichtag auf.

*Lean:* `Research.ActionChoice.BalancedMotor.matched_cancel` · *Geltung:* Gemeinsame Paarindizes, lineare Integration bis zum Messzeitpunkt und keine vorzeitige Auslösung oder Rücksetzung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontaktzahlen allein sichern keine Aufhebung. Entscheidend sind die zugestellten Beiträge und deren zeitliche Lage.

**KM-1947 · LAW · Von der lokalen Antriebsdifferenz zur Motorwahl**

> Bei entgegengesetzten Antrieben und positiver Schwelle erreicht ein Motorweg den geforderten Zeitvorsprung genau dann, wenn sein früher Nettoantrieb die Schwelle erreicht und den anderen Nettoantrieb übersteigt.

*Lean:* `Research.ActionChoice.BalancedMotor.selection_iff` · *Geltung:* Zwei vorbereitete Motorwege mit gleicher früher und später Quorumzeit. Der geforderte Vorsprung ist positiv und höchstens die Zeitdifferenz der Quoren. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die extern beobachtete erste Quorumzeit lässt sich unter diesen Bedingungen mit den Zustellungen an die Vergleichszellen abgleichen.

**KM-1948 · LAW · Warten innerhalb der offenen Vergleichsmarge**

> Keiner der beiden Motorwege erreicht den geforderten Zeitvorsprung genau dann, wenn der Betrag der Antriebsdifferenz kleiner als die positive Schwelle ist.

*Lean:* `Research.ActionChoice.BalancedMotor.wait_iff` · *Geltung:* Gespiegelte Zustellungen und gleiche frühe und späte Quorumzeiten mit ausreichender zeitlicher Trennung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1947 · *Status:* bewiesen

*NERVA:* Auch bei verschiedenen Nettoeingängen ist Warten möglich. Auf der positiven oder negativen Grenze gewinnt bereits ein Weg.

**KM-1949 · IMP · Eine verspätete Gegenhemmung kann einen frühen Vorsprung erzeugen**

> Trotz je zweier gleich starker Impulse gewinnt eine Seite früh, wenn nur die Gegenhemmung dieser Seite erst einen Zeitschritt nach der Entscheidung ankommt.

*Lean:* `Research.ActionChoice.BalancedMotor.late_cross_false_lead` · *Geltung:* Zwei Beiträge zu je 0,125 pro Weg, Schwelle 0,18, inklusiver Stichtag und einmalige Entscheidung über das erste Quorum. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Laufzeitverschiebung kann einen Unterschied in der erlernten Vorhersagestärke vortäuschen.

**KM-1950 · IMP · Der Stichtag kann die Rangfolge zweier Impulsfolgen umkehren**

> Zwei frühe Impulse gewinnen vor Ankunft von vier späteren Impulsen. Nach Ankunft beider Gruppen gewinnt im passiven Vergleich die andere Seite.

*Lean:* `Research.ActionChoice.BalancedMotor.raw_order_reversal` · *Geltung:* Gleiche gelieferte Einzelstärken, zwei getrennte Stichtage, kein Abklingen und keine Rücksetzung zwischen den betrachteten Zeitpunkten. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Gesamtzahl der gesendeten Ereignisse bestimmt vor Ende des Zustellfensters die erste Motorwahl nicht eindeutig.

**KM-1951 · LAW · Exakte Übernahme einer Verschiebungsweite**

> Der Betrag der Bildverschiebung eines festen Punktes bleibt in zwei aufeinanderfolgenden Kameraschritten genau dann gleich, wenn die seitlichen Schrittweiten im Betrag übereinstimmen.

*Lean:* `Research.Perception.StepTransfer.magnitude_transfer_iff` · *Geltung:* Lochkamera, konstante positive Brennweite und Tiefe, reine Querbewegung und derselbe sichtbare Punkt in allen drei Bildern. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine exakte Vorhersage des Verschiebungsbetrags muss einen Wechsel der Schrittlänge berücksichtigen.

**KM-1952 · IMP · Richtiger Tiefenrang trotz zweier falscher Beträge**

> Bei zwei positiven verschiedenen Tiefen und zwei von null verschiedenen Querbewegungen ungleicher Länge bleiben die Verschiebungsbeträge gleich geordnet, obwohl sich beide Beträge ändern.

*Lean:* `Research.Perception.StepTransfer.rank_without_size` · *Geltung:* Zwei feste, in drei Bildern korrekt zugeordnete Punkte einer seitlich verschobenen Lochkamera mit konstanter positiver Brennweite. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-1931, KM-1951 · *Status:* bewiesen

*NERVA:* Zusätzlich zum Tiefenrang sollte die Abweichung der vorhergesagten Verschiebungsweiten gemessen werden.

**KM-1953 · IMP · Gleiches mittleres Bild und gleiche Aktion bei vertauschtem Rang**

> Wenn Bild und Aktion im Paar übereinstimmen, die Zielränge aber verschieden sind, kann kein deterministischer Leser dieser beiden Angaben beide Fälle treffen.

*Lean:* `Research.Perception.StepTransfer.middle_action_exclusion` · *Geltung:* Zwei Fälle mit identischem vollständigem Beobachtungsschlüssel ohne abweichenden internen Zustand oder zusätzliche Auswahl der Messorte. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-363 · *Status:* bewiesen

*NERVA:* Beide richtigen Rangentscheidungen in einem solchen Paar erfordern eine weitere unterscheidende Information.

### 5.4 Mathematische Systemmodelle

*Wie verhalten sich konkrete Kombinationen von Regeln?*

**Lean-Module:** `Research.Integration.RuleInteraction`, `Research.Integration.Counterexamples`, `Research.Cognitive.PlasticPair`, `Research.Cognitive.ContextContact`, `Research.Cognitive.ContextSupport`, `Research.Cognitive.RelativeBinding`, `Research.Cognitive.SpacingCollision`, `Research.Integration.LearnedBinding`, `Research.Model.TwoAssociation`, `Research.Model.SoftLanding`, `Research.Model.Sequential`, `Research.Model.Horizon`, `Research.Model.Coupling`, `Research.Model.PoolProjection`, `Research.Model.Combined`, `Research.Model.RecruitedNetwork`, `Research.Model.RecruitedEvaluation`, `Research.Model.RecruitedProtection`, `Research.Model.Grounding`, `Research.Model.PairedMotor`, `Research.Model.FastMemory`, `Research.Model.SequenceMemory`, `Research.Model.PassageMemory`, `Research.Model.PlasticMemory`, `Research.Model.DocumentMemory`, `Research.Model.ContextMemory`, `Research.Model.EditMemory`, `Research.Model.WorkingMemory`, `Research.Model.VisualReader`, `Research.Model.BindingReader`, `Research.Model.AnswerMemory`, `Research.Model.CapabilityLab`, `Research.Model.Corroboration`, `Research.Model.Allocation`, `Research.Model.Clarification`, `Research.Model.RoleMemory`, `Research.Model.RoleFeedback`, `Research.Model.PathUpdate`, `Research.Model.SegmentMemory`, `Research.Model.QuantityMemory`, `Research.Model.Regionalization`, `Research.Model.RegionalRecall`, `Research.Generalization`, `Research.Tissue`, `Research.Perception`

**Quellen:** `research/lean/Research/Model/QuantityMemory.lean`, `research/lean/Research/Model/Regionalization.lean`, `research/lean/Research/Model/RegionalRecall.lean`, `research/lean/Research/Generalization.lean`, `research/lean/Research/Tissue.lean`, `research/lean/Research/Perception.lean`, `research/lean/Research/Model/TwoAssociation.lean`, `research/lean/Research/Model/SoftLanding.lean`, `research/lean/Research/Model/Sequential.lean`, `research/lean/Research/Model/Horizon.lean`, `research/lean/Research/Model/Coupling.lean`, `research/lean/Research/Model/PoolProjection.lean`, `research/lean/Research/Model/Combined.lean`, `research/lean/Research/Model/RecruitedNetwork.lean`, `research/lean/Research/Model/RecruitedEvaluation.lean`, `research/lean/Research/Model/RecruitedProtection.lean`, `research/lean/Research/Model/Grounding.lean`, `research/lean/Research/Model/PairedMotor.lean`, `research/lean/Research/Model/FastMemory.lean`, `research/lean/Research/Model/SequenceMemory.lean`, `research/lean/Research/Model/PassageMemory.lean`, `research/lean/Research/Model/PlasticMemory.lean`, `research/lean/Research/Model/DocumentMemory.lean`, `research/lean/Research/Model/ContextMemory.lean`, `research/lean/Research/Model/EditMemory.lean`, `research/lean/Research/Model/WorkingMemory.lean`, `research/lean/Research/Model/VisualReader.lean`, `research/lean/Research/Model/BindingReader.lean`, `research/lean/Research/Model/AnswerMemory.lean`, `research/lean/Research/Model/CapabilityLab.lean`, `research/lean/Research/Model/Corroboration.lean`, `research/lean/Research/Model/Allocation.lean`, `research/lean/Research/Model/Clarification.lean`, `research/lean/Research/Model/RoleMemory.lean`, `research/lean/Research/Model/RoleFeedback.lean`, `research/lean/Research/Model/PathUpdate.lean`, `research/lean/Research/Model/SegmentMemory.lean`

**KM-060 · DEF · Das Zwei-Assoziations-Modell (TAM)**

> Das kleinste Modell, das den ersten Meilenstein trägt: zwei Gedächtniskanäle, eine BCM-artige Lernregel, eine harte Klemmung.

*Lean:* `Research.Tam.system` · *Geltung:* Nur das TAM; nicht NERVA. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* — · *Hängt ab von:* KM-001 · *Träger:* 30 Hilfssätze · *Status:* bewiesen

*NERVA:* Das mathematische Grundlagenmodell des Forschungsbereichs.

**KM-061 · DEF · Die BCM-artige Lernregel des TAM**

> `delta = eta · drive · (spur − theta)`, anschließend auf `[0, wMax]` geklemmt. Der Lerndruck ist positiv oberhalb und negativ unterhalb der Depressionsschwelle `theta`.

*Lean:* `Research.Tam.State.delta` · *Geltung:* Nur das TAM. · *Annahmen:* A1 zulässige Parameter · *Ziele:* — · *Hängt ab von:* KM-060 · *Status:* bewiesen

*NERVA:* Das Modell, in dem der Meilenstein und seine Grenzen untersucht werden.

**KM-062 · LAW · Der postsynaptische Antrieb ist positiv**

> Der Antrieb `traceA·wA + traceB·wB + d` ist unter der Invariante strikt positiv; das Vorzeichen des Lerndrucks wird allein durch `spur − theta` bestimmt.

*Lean:* `Research.Tam.drive_pos` · *Geltung:* Nur das TAM; unter `Params.Valid` und der Zustandsinvariante. · *Annahmen:* A1 zulässige Parameter · *Ziele:* — · *Hängt ab von:* KM-060, KM-061 · *Status:* bewiesen

*NERVA:* Trennt die Rolle der Schwelle von der Rolle des Antriebs.

**KM-063 · LAW · Die Invarianten des TAM**

> Über alle erreichbaren Zustände bleiben Spur, Gewicht und Gewichtsgrenzen in ihren Schranken.

*Lean:* `Research.Tam.inv_reachable` · *Geltung:* Nur das TAM; alle Reizfolgen. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-060 · *Träger:* 8 Hilfssätze · *Status:* bewiesen

*NERVA:* Die formale Grundlage dafür, dass das Modell stabil ist.

**KM-064 · LAW · Die Schranken des TAM**

> Gedächtnisinhalt, Ausgabe und Antwort des TAM sind durch `wMax` beschäftigt.

*Lean:* `Research.Tam.mem_le` · *Geltung:* Nur das TAM; erreichbare Zustände. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-063 · *Status:* bewiesen

*NERVA:* G0 des Modells in quantitativer Form.

**KM-065 · LAW · Das TAM erfüllt Lokalität**

> Es gibt *eine* Regel für alle Kanäle; der Lernpfad sieht keine globale Größe, kein Label, keine Belohnung.

*Lean:* `Research.Tam.tam_locality` · *Geltung:* Nur das TAM. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-018, KM-060 · *Status:* bewiesen

*NERVA:* Das TAM erfüllt die Rahmenbedingung R5 — und scheitert trotzdem an Kanalunabhängigkeit (KM-082).

**KM-066 · IMP · Unter `rho·peak < theta` scheitert die Erhaltung**

> Fällt die Spur der zuerst gelernten Assoziation unter die Depressionsschwelle, so wird der Kanal beim Erwerb der zweiten Assoziation deprimiert; der Meilenstein ist in diesem Fall **nicht** erfüllbar.

*Lean:* `Research.Tam.run_ab_wA_lt` · *Geltung:* Nur das TAM; unter `Params.Valid`. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-060, KM-061 · *Status:* bewiesen

*NERVA:* Die Erhaltung ist an eine *quantitative* Randbedingung geknüpft, nicht an das Prinzip (F-2).

**KM-067 · SUF · Unter `rho·peak ≥ theta` gelingt die Erhaltung**

> Erreicht die Spur der ersten Assoziation die Depressionsschwelle, so überlebt ihr Kanal den Erwerb der zweiten Assoziation.

*Lean:* `Research.Tam.run_ab_wA_ge` · *Geltung:* Nur das TAM; unter `Params.Valid`. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-066 · *Status:* bewiesen

*NERVA:* Die hinreichende Seite derselben Bedingung.

**KM-068 · SUF · Der erste Meilenstein ist erfüllbar**

> Es gibt Parameter, unter denen ein lokal lernendes System zwei unabhängige Assoziationen nacheinander erwirbt und gemeinsam abruft.

*Lean:* `Research.Tam.milestone_two_association` · *Geltung:* Nur das TAM; unter `Params.Valid` und `rho·peak ≥ theta`. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle, A6 Lokalität · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-019, KM-023, KM-065, KM-067 · *Träger:* 6 Hilfssätze · *Status:* bewiesen

*NERVA:* Der erste Meilenstein von SPEC §8 in quantifizierter Form.

**KM-069 · SUF · Der Meilenstein mit konkretem Parameterset**

> Für `eta=1, rho=1/2, peak=1, theta=1/2, d=1, wMax=1` ist der Meilenstein erfüllt.

*Lean:* `Research.Tam.milestone_concrete` · *Geltung:* Nur das TAM; ein konkretes Parameterset. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-068 · *Status:* bewiesen

*NERVA:* Macht die Erhaltungsbedingung numerisch überprüfbar.

**KM-070 · LAW · Die weiche Landung trägt denselben Meilenstein**

> Ersetzt man die harte Klemmung durch die weiche Landung der Produktivbibliothek (`NERVA.softUpdate`), so bleibt der Meilenstein unter derselben Einzelannahme `rho·peak ≥ theta` bestehen.

*Lean:* `Research.Tam.soft_milestone` · *Geltung:* Nur das TAM mit weicher Landung. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle, A6 Lokalität · *Ziele:* G0 Stabilität, G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-068 · *Träger:* 12 Hilfssätze · *Status:* bewiesen

*NERVA:* Entscheidend für die Übertragbarkeit: der Meilenstein ist kein Artefakt der Klemm-Modellierung (F-3).

**KM-071 · LAW · Die weiche Landung erhält die Schranken**

> Die weiche Landung hält die Gewichte in ihren Grenzen und erhält die Stabilität des Modells.

*Lean:* `Research.Tam.soft_stability` · *Geltung:* Nur das TAM mit weicher Landung. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-063 · *Status:* bewiesen

*NERVA:* G0 des Modells unter der Regel der Produktivbibliothek.

**KM-072 · IMP · Die weiche Landung erreicht die obere Schranke nie**

> Unter der weichen Landung ist die obere Gewichtsschranke unerreichbar.

*Lean:* `Research.Tam.softUpdate_lt_max` · *Geltung:* Die Regel `NERVA.softUpdate` für beliebige Schranken. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-070 · *Status:* bewiesen

*NERVA:* Der verbleibende Spielraum für strukturelle Plastizität (F-4, M-7).

**KM-073 · LAW · Ohne Lerndruck bleibt ein Kanal unverändert**

> Ohne Lerndruck bleibt das Gewicht eines Kanals exakt unverändert; die weiche Landung wirkt nicht *revitalisierend*.

*Lean:* `Research.Tam.softUpdate_at_zero_nonpos` · *Geltung:* Nur das TAM mit weicher Landung. · *Annahmen:* A1 zulässige Parameter · *Ziele:* — · *Hängt ab von:* KM-070 · *Status:* bewiesen

*NERVA:* Die Grundlage der Kreuzrede-Ausschlüsse in `Selectivity`.

**KM-074 · SUF · Beide Assoziationen aus *einer* Lernhistorie**

> Es gibt Parameter, unter denen beide Assoziationen nacheinander in derselben Lernhistorie erworben, anschließend gemeinsam abgerufen und dabei kanalrein getrennt werden.

*Lean:* `Research.Tam.milestone_joint` · *Geltung:* Nur das TAM; unter `Params.Valid` und `rho·peak ≥ theta`. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle, A6 Lokalität · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-020, KM-021, KM-068 · *Träger:* 8 Hilfssätze · *Status:* bewiesen

*NERVA:* Schließt die Lücke, dass der ursprüngliche Meilenstein den Erwerb von B aus dem *Anfangszustand* bewies, nicht aus der Historie nach A.

**KM-075 · SUF · Der gemeinsame Meilenstein mit skalenrelativer Schwelle**

> Für die Meilensteinparameter erreicht der Erwerb die Hälfte der Spuramplitude (`ε = 1/2`) — eine feste Größe relativ zum Signal, nicht eine beliebig kleine Verbesserung.

*Lean:* `Research.Tam.milestone_joint_concrete` · *Geltung:* Nur das TAM; ein konkretes Parameterset. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-019, KM-074 · *Status:* bewiesen

*NERVA:* Schließt die Lücke der frei wählbaren Erfolgsschwellen.

**KM-076 · LAW · Der Depressionsdruck kippt unterhalb der Schwelle**

> Liegt die Spur des Kanals A unter der Depressionsschwelle, so ist der Lerndruck auf A negativ; liegt sie hinreichend weit darunter, ist er mindestens `− eta·d·theta/2`.

*Lean:* `Research.Tam.abSeq_pressure_neg` · *Geltung:* Nur das TAM; unter `Params.Valid`. · *Annahmen:* A1 zulässige Parameter · *Ziele:* — · *Hängt ab von:* KM-061, KM-062 · *Status:* bewiesen

*NERVA:* Der erste Schritt zum zwangsläufigen Vergessen (KM-078).

**KM-077 · LAW · Das Gewicht fällt linear gegen null**

> Ab dem Punkt, an dem der Spur die Hälfte der Schwelle unterschreitet, fällt `wA` in jedem weiteren B-Schritt um mindestens `eta·d·theta/2` und bleibt bei null.

*Lean:* `Research.Tam.abSeq_wA_bound` · *Geltung:* Nur das TAM; unter `Params.Valid` und `theta > 0`. · *Annahmen:* A1 zulässige Parameter, A9 positive Depressionsschwelle · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-076 · *Träger:* 4 Hilfssätze · *Status:* bewiesen

*NERVA:* Die quantitative Form des Vergessens.

**KM-078 · IMP · Das TAM speichert A nicht dauerhaft**

> Unter `theta > 0` gibt es zu jedem positiven Schwellwert eine Fortsetzung, unter der der Inhalt des Kanals A darunter fällt; der Gedächtnisinhalt erreicht sogar exakt null.

*Lean:* `Research.Tam.tam_no_durable_retention_A` · *Geltung:* Nur das TAM; unter `Params.Valid` und `theta > 0`. · *Annahmen:* A1 zulässige Parameter, A9 positive Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-076, KM-077 · *Träger:* 6 Hilfssätze · *Status:* bewiesen

*NERVA:* Die Erhaltung des Meilensteins gilt für *einen* Schritt, nicht für die Zeit. Das ist eine Grenze des Modells, kein Fehler (F-10).

**KM-079 · LAW · Der Antrieb wächst streng mit dem fremden Kanal**

> Der postsynaptische Antrieb ist monoton im Gewicht `wB` des anderen Kanals und bei positiver Spur sogar streng monoton.

*Lean:* `Research.Tam.drive_strict_wB` · *Geltung:* Nur das TAM; die Kopplung ist symmetrisch. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-062 · *Status:* bewiesen

*NERVA:* Die quantifizierte Ursache der Kanalkopplung (KM-082).

**KM-080 · LAW · Die Aktualisierung von Kanal A folgt Kanal B**

> Die begrenzte Aktualisierung von `wA` ist monoton in `wB` und streng monoton, solange beide Rohwerte strikt zwischen den Schranken liegen.

*Lean:* `Research.Tam.updateA_strict` · *Geltung:* Nur das TAM. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-079 · *Status:* bewiesen

*NERVA:* Die Kopplung wirkt sich messbar auf die Aktualisierung aus.

**KM-081 · IMP · Die Kanäle des TAM sind gekoppelt**

> Zwei Zustände, die sich ausschließlich im Gewicht `wB` unterscheiden, führen zu verschiedenen Aktualisierungen von `wA` (`1/2` gegen `3/4`).

*Lean:* `Research.Tam.milestone_update_coupled` · *Geltung:* Nur das TAM; bei den Meilensteinparametern. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-079, KM-080 · *Status:* bewiesen

*NERVA:* Das formale Gegenbeispiel X-5.

**KM-082 · IMP · Das TAM erfüllt Kanalunabhängigkeit nicht**

> Das TAM erfüllt `Locality` und verletzt dennoch `ChannelIndependence`.

*Lean:* `Research.Tam.locality_not_sufficient` · *Geltung:* Nur das TAM; bei den Meilensteinparametern. · *Annahmen:* A6 Lokalität · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-065, KM-081 · *Status:* bewiesen

*NERVA:* Die Antwort auf die offene Frage: Lokalität schließt *indirekte* Wechselwirkungen über die postsynaptische Aktivität nicht aus (F-8, F-11).

**KM-083 · LAW · Der Spurabfall der Bibliothek ist der des Modells**

> `NERVA.decayFactor` liegt in `(0,1]`, ist monoton in der verstrichenen Zeit und halbiert sich nach der Zeitkonstante `tau·ln2`.

*Lean:* `NERVALink.decayFactor_half` · *Geltung:* Die Bibliotheksregel `NERVA.decayFactor`; setzt `tau > 0` voraus. · *Annahmen:* A7 positive Zeitkonstante · *Ziele:* — · *Hängt ab von:* KM-060 · *Status:* bewiesen

*NERVA:* Die Brücke: der Parameter `rho` des TAM ist in NERVA realisierbar.

**KM-084 · LAW · Die weiche Landung erhält die Schranken der Bibliothek**

> `NERVA.softUpdate` hält die Gewichte in den von `NERVA.WeightBounds` gesetzten Grenzen und erzeugt ohne Lerndruck keine Revitalisierung.

*Lean:* `NERVALink.soft_landing_preserves_bounds` · *Geltung:* Die Bibliotheksregel `NERVA.softUpdate`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-070 · *Status:* bewiesen

*NERVA:* Die Brücke für die Schrankenerhaltung unter der Produktivregel.

**KM-085 · IMP · Die Produktivregel erreicht die Schranke nie**

> Auch `NERVA.softUpdate` erreicht die obere Schranke nicht.

*Lean:* `NERVALink.soft_landing_never_reaches_bound` · *Geltung:* Die Bibliotheksregel `NERVA.softUpdate`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-084 · *Status:* bewiesen

*NERVA:* Der Spielraum für strukturelle Plastizität ist auch in der Bibliothek vorhanden.

**KM-145 · ASM · A1 — Zulässige Parameter des TAM**

> `0 < eta`, `0 < rho < 1`, `0 ≤ theta < peak`, `0 < d`, `0 < wMax`.

*Geltung:* Nur das TAM; der Rahmen selbst ist parameterfrei. · *Annahmen:* A1 zulässige Parameter · *Ziele:* — · *Hängt ab von:* KM-060 · *Status:* bewiesen

*NERVA:* Technische Zulässigkeitsbedingung; `rho < 1` ist *nicht* beliebig.

**KM-146 · ASM · A2 — Die Spur überlebt die Depressionsschwelle**

> `rho · peak ≥ theta`.

*Geltung:* Nur das TAM; die entscheidende Randbedingung des Meilensteins. · *Annahmen:* A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-066, KM-067 · *Status:* bewiesen

*NERVA:* In der Rust-Konfiguration **nicht** explizit garantiert — ein Übergabepunkt an die Praxis.

**KM-147 · ASM · A9 — Positive Depressionsschwelle**

> `0 < theta`.

*Geltung:* Nur das TAM; `Params.Valid` erlaubt bisher nur `0 ≤ theta`. · *Annahmen:* A9 positive Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-078 · *Status:* bewiesen

*NERVA:* `theta = 0` wäre ein Entartungsfall: ohne Depression kann der Kanal nicht vergessen.

**KM-148 · ASM · A7 — Positive Dämpfungszeitkonstante**

> `tau > 0` bei der Dämpfung.

*Geltung:* Die Bibliotheksregel `NERVA.decayFactor`. · *Annahmen:* A7 positive Zeitkonstante · *Ziele:* — · *Hängt ab von:* KM-083 · *Status:* bewiesen

*NERVA:* Technische Zulässigkeitsbedingung; in der Bibliothek geprüft.

**KM-149 · LAW · Budgeterhaltung der gesättigten Konkurrenzprojektion**

> Die projizierten Gewichte summieren sich zum effektiven Budget.

*Lean:* `Research.PoolProjection.normalize_sum` · *Geltung:* Endlicher eingehender Pool, nichtnegatives Budget, Rechnung über ℝ. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erfasst die Sättigung je positiver Synapse bei Gewicht 2.

**KM-150 · LAW · Nullgewichte unter Konkurrenz**

> Eine ursprünglich gewichtlose Synapse bleibt nach der Projektion gewichtslos.

*Lean:* `Research.PoolProjection.normalize_zero` · *Geltung:* Endlicher eingehender Pool und nichtnegatives Budget. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-149 · *Status:* bewiesen

*NERVA:* Die Normalisierung weist einem Nullgewicht auch bei Budgetüberschuss keine Masse zu.

**KM-151 · LAW · Eindeutiger Output der gesättigten Projektion**

> Alle gemeinsamen Skalierungen, die das effektive Budget erreichen, ergeben dieselben Gewichte.

*Lean:* `Research.PoolProjection.normalize_eq_of_sum` · *Geltung:* Endlicher eingehender Pool, Rechnung über ℝ. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-149 · *Status:* bewiesen

*NERVA:* Erlaubt Vergleich mit konkreten Skalierungen trotz möglicher Mehrdeutigkeit des Skalierungsfaktors.

**KM-152 · LAW · Schranken über Folgen gemeinsamer Zeitstapel**

> Gewicht, intrinsischer Strom und struktureller Antrieb bleiben in ihren jeweiligen Intervallen.

*Lean:* `Research.Combined.sequence_inBounds` · *Geltung:* Ein Zielneuron mit Pool und reduzierter LIF-Dynamik, direkte Pair-STDP-Publikation über ℝ. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-149 · *Status:* bewiesen

*NERVA:* Sichert die drei Teilinvarianten bei kombinierter Plastizität und Wartung.

**KM-153 · LAW · Wartung folgt der Spike-Entscheidung**

> Eine Änderung der Wartungsdaten ändert die Spike-Entscheidung desselben Zeitstapels im Modell nicht.

*Lean:* `Research.Combined.spike_independent_of_current_maintenance` · *Geltung:* Ein Zeitstapel der reduzierten Zell- und Pooldynamik. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Prüft eine kausale Folge der Rust-Ereignisreihenfolge.

**KM-154 · LAW · Konkurrenz koppelt Lernen an die übrigen Poolgewichte**

> Ein positiver Paarbeitrag an der ersten Synapse schwächt die zweite durch das gemeinsame Budget.

*Lean:* `Research.Combined.single_pair_competition_interference` · *Geltung:* Zweierpool mit positiven Gewichten, erstes Gewicht unter 2 und Budget in (0, 2]. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-149, KM-151 · *Status:* bewiesen

*NERVA:* Die zweite Synapse verliert Gewicht auch ohne eigenen Paarbeitrag.

**KM-155 · LAW · Gewichtsschranken im 4×8×4-Netz**

> Alle Gewichte bleiben nach beliebigen endlichen Folgen sensorischer Reize im Intervall [0,2].

*Lean:* `Research.RecruitedNetwork.run_inBounds` · *Geltung:* Diskretes Rekrutierungsnetz mit ganzzahligen Gewichten und leerer Initialisierung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Sichert die Gewichtsinvariante des Kandidaten über alle Lernfolgen.

**KM-156 · LAW · Gebildete Verbindungen bleiben gewichtet**

> Ein Lernschritt vermindert kein Gewicht in einer der beiden Schichten.

*Lean:* `Research.RecruitedNetwork.step_preserves_connections` · *Geltung:* Diskretes 4×8×4-Modell mit additiver lokaler Koinzidenzregel. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Liefert eine strukturelle Erhaltungsaussage für den Modellkandidaten.

**KM-157 · LAW · Positive Träger bestimmen die native Ausgabe**

> Zustände mit denselben positiven Verbindungen ergeben bei gleichem Reiz denselben Ausgang.

*Lean:* `Research.RecruitedNetwork.readout_sameSupport` · *Geltung:* Diskretes Rekrutierungsnetz bei festen Zellprioritäten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Reduziert den Erhaltungsbeweis für den Modellkandidaten auf den Träger seiner Gewichte.

**KM-158 · LAW · Äquivarianz der Zellzuordnung**

> Gleichzeitige Umbenennung der Zellen und ihrer Prioritäten kommutiert mit jeder Lernfolge.

*Lean:* `Research.RecruitedNetwork.run_reindex` · *Geltung:* Beliebige Reizfolgen und unabhängige Permutationen beider lernender Schichten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zellindizes legen keine semantischen Gedächtnisrollen fest.

**KM-159 · LAW · Stille Einzelreiz-Kontrolle vor Erwerb**

> Ein Teilreiz allein löst vor dem Erwerb an keiner Ausgangszelle Aktivität aus.

*Lean:* `Research.RecruitedNetwork.initial_singleton_silent` · *Geltung:* Leere Initialisierung, die vier möglichen Einzelreize und alle Zellprioritäten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontrolliert, dass der native Teilreizabruf erst durch Erfahrung verfügbar wird.

**KM-160 · SUF · Getrennte Verarbeitungszellen für zwei disjunkte Reizpaare**

> Bei allen Zellprioritäten aktivieren die Teilreize zweier gelernter Paare unterschiedliche Verarbeitungszellen.

*Lean:* `Research.RecruitedNetwork.disjoint_pair_hidden_recall_all_seeds` · *Geltung:* Zwei disjunkte Zweikanalreize in festgelegter Erwerbsreihenfolge, anschließende Einzelreize. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-158, KM-159 · *Status:* bewiesen

*NERVA:* Ein positives Spezialisierungsbeispiel für das 4×8×4-Modell.

**KM-161 · SUF · Nativer Teilreizabruf**

> Jeder Teilreiz aktiviert nach dem Erwerb genau den zugehörigen nativen Ausgang.

*Lean:* `Research.RecruitedNetwork.disjoint_pair_output_recall_all_seeds` · *Geltung:* Zwei disjunkte Zweikanalreize mit vier möglichen Einzelreizabfragen und allen Seeds. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-158, KM-160 · *Status:* bewiesen

*NERVA:* Der Abruf läuft im Netzwerk bis zur Ausgangszelle.

**KM-162 · LAW · Abruf des ersten Paars vor dem zweiten Erwerb**

> Teilreiz 0 aktiviert nach dem ersten Paar den Ausgang 3 bei Identitätspriorität.

*Lean:* `Research.RecruitedNetwork.first_pair_recall_before_second` · *Geltung:* Identitätsseed, Erwerb von (0,1), Abfrage von Eingang 0. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-159, KM-161 · *Status:* bewiesen

*NERVA:* Der Ausgang erlaubt einen Vorher-Nachher-Vergleich für den zweiten Erwerb.

**KM-163 · LAW · Erwerbsreihenfolge beeinflusst die Ausgangszuordnung**

> Beim Tausch der beiden Lernereignisse wird Eingang 0 am zuvor zweiten Ausgang abrufbar.

*Lean:* `Research.RecruitedNetwork.reversed_order_recall` · *Geltung:* Identitätsseed und vertauschte Reihenfolge der beiden disjunkten Paare. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-161 · *Status:* bewiesen

*NERVA:* Dieselbe Initialisierung kann je nach Erfahrung verschiedene Gedächtniszuordnungen erwerben.

**KM-164 · SUF · Exakte Vorhersagepartition für die Testumwelt**

> Zwei Teilreize haben genau dann dieselbe native Ausgabe, wenn ihre Referenzverteilungen des künftigen Gruppensymbols gleich sind.

*Lean:* `Research.RecruitedNetwork.native_readout_exact_predictive_partition` · *Geltung:* Äußere paarweise Gruppensymbolreferenz und die vier Einzelreizabfragen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-161 · *Status:* bewiesen

*NERVA:* Verbindet den nativen Ausgang mit einem unabhängigen Maßstab für Informationserhalt.

**KM-165 · SUF · Erhalt unter beliebigen Wiederholungsfolgen**

> Weitere Präsentationen beliebiger Folgen der beiden gelernten Paare erhalten den nativen Ausgang für jede spätere Abfrage.

*Lean:* `Research.RecruitedNetwork.repeated_pairs_preserve_readout` · *Geltung:* Disjunkte erworbene Paare, alle Zellprioritäten, beliebig viele Wiederholungen und jede binäre Vierkanalabfrage. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-157, KM-158, KM-161 · *Status:* bewiesen

*NERVA:* Der Abruf ist bei aktivem Lernen unter diesem Wiederholungsprotokoll invariant.

**KM-166 · IMP · Überlappende Erfahrung kann den Abruf umlenken**

> Ein neuer überlappender Reiz kann bei monotonen Gewichten eine andere native Ausgangszelle für einen früheren Teilreiz bewirken.

*Lean:* `Research.RecruitedNetwork.overlap_alters_readout` · *Geltung:* Überlappungsregel, Identitätsseed, Erwerb von (0,1) und (2,3) und zusätzlicher Reiz (0,2). · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-156, KM-161 · *Status:* bewiesen

*NERVA:* Prüft eine funktionale Interferenz durch neue Verbindungen trotz struktureller Erhaltung.

**KM-167 · LAW · Koinzidenzkontrolle mit getrennten Einzelreizen**

> Beliebige Folgen getrennter Einzelreize lassen die leere Initialisierung unverändert.

*Lean:* `Research.RecruitedNetwork.split_singletons_control` · *Geltung:* Diskretes 4×8×4-Modell mit leerer Initialisierung und allen Zellprioritäten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-159, KM-160 · *Status:* bewiesen

*NERVA:* Kontrolliert die kausale Bedeutung der sensorischen Koinzidenz im Modell.

**KM-168 · LAW · Lokaler Abgleich erhält gebildete eingehende Träger**

> Bei vollständiger Deckung aktiver Afferenzen bleibt der positive Träger einer bereits belegten Verarbeitungszelle invariant.

*Lean:* `Research.RecruitedNetwork.covered_occupied_input_support` · *Geltung:* Lokale Deckungsregel, beliebige binäre Eingabe, bereits gebildete Afferenz. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-156, KM-166 · *Status:* bewiesen

*NERVA:* Schützt die Zugehörigkeit eines gelernten Reizes und lässt weitere Verstärkung zu.

**KM-169 · LAW · Schicht mit genau einem Gewinner erhält bestehende Ausgänge**

> Die bereits gebildete Ausgangsafferenzmenge bleibt unverändert, wenn der Hemmpool höchstens eine aktive Afferenz liefert.

*Lean:* `Research.RecruitedNetwork.occupied_output_support` · *Geltung:* 4×8×4-Netz für beide Eingangsregeln und beliebige binäre Eingabe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-156 · *Status:* bewiesen

*NERVA:* Erhält die native Verbindung des erworbenen Pfads zur Ausgangsschicht.

**KM-170 · SUF · Deckungsregel erhält alte Teilreizabrufe unter beliebigem Weiterlernen**

> Nach den zwei disjunkten Lernpaaren führt jeder alte Einzelreiz auch nach weiteren beliebigen Eingaben zum selben nativen Ausgang.

*Lean:* `Research.RecruitedNetwork.covered_recall_preserved` · *Geltung:* Lokale Deckungsregel, zwei definierte disjunkte Lernpaare, alle Zellprioritäten und jede endliche Folge binärer Vierkanalreize. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-158, KM-168, KM-169 · *Status:* bewiesen

*NERVA:* Der Nachweis schließt den zuvor konstruierten Interferenzfall für diese Teilreize aus.

**KM-171 · SUF · Mischreiz erwirbt einen dritten Ausgang**

> Der volle Mischreiz erreicht nach seiner Präsentation einen neuen dritten nativen Ausgang.

*Lean:* `Research.RecruitedNetwork.covered_mixed_pair_new_output` · *Geltung:* Zuerst (0,1) und (2,3), dann (0,2), für alle Zellprioritäten. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-168, KM-170 · *Status:* bewiesen

*NERVA:* Der Erhalt alter Abrufe lässt weiteren Erwerb bei freier Kapazität zu.

**KM-172 · SUF · Erhalt der Vorhersagepartition bei weiterem Training**

> Die Deckungsregel erhält die exakte Vorhersagepartition der vier ursprünglichen Einzelreize nach jeder weiteren Lernfolge.

*Lean:* `Research.RecruitedNetwork.covered_predictive_partition_preserved` · *Geltung:* Ursprüngliche Testumwelt und Einzelreizabfragen, beliebige binäre Folgereize. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-164, KM-170 · *Status:* bewiesen

*NERVA:* Verbindet den Erhalt nativer Ausgaben mit dem vorab definierten Informationserhalt.

**KM-173 · SUF · Der Mischreiz bildet einen neuen synaptischen Pfad**

> Beide Eingangsafferenzen und die Ausgangsafferenz des neuen Pfads wechseln von null zu einem positiven Gewicht.

*Lean:* `Research.RecruitedNetwork.covered_mixed_pair_forms_path` · *Geltung:* Zuerst (0,1) und (2,3), dann (0,2), für alle Zellprioritäten. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-168, KM-171 · *Status:* bewiesen

*NERVA:* Belegt den Erwerb des Pfads zusätzlich zu seinem sichtbaren Ausgang.

**KM-174 · IMP · Grenze eines Decoders allein auf der physischen Ausgangs-ID**

> Ein fester Decoder der nativen Ausgabe kann den beiden Reizpaaren nicht unter allen Permutationen der Zellprioritäten zwei verschiedene feste Referenzwerte zuordnen.

*Lean:* `Research.RecruitedNetwork.no_seed_blind_class_decoder` · *Geltung:* Diskretes 4×8×4-Modell mit Abgleich nach zwei disjunkten Paaren. Der Decoder erhält ausschließlich den nativen Ausgangsvektor. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-170, KM-172 · *Status:* bewiesen

*NERVA:* Eine seedübergreifende Referenz kann die Vorhersagepartition über Gleichheit prüfen. Benannte Klassen oder Posteriorwerte benötigen zusätzliche, vorab spezifizierte Information.

**KM-175 · SUF · Beobachtungsäquivalenz innerhalb eines Koinzidenzfensters**

> Wenn alle Ankünfte im jeweiligen geschlossenen Fenster liegen, stimmt ihre beobachtete Quellenfolge mit der Zeitstempel-freien Quellenfolge überein.

*Lean:* `Research.RecruitedNetwork.timed_observation_eq_sources` · *Geltung:* Endliche Vierkanalfolgen mit einem expliziten Startzeitpunkt pro Fenster. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-172 · *Status:* bewiesen

*NERVA:* Formuliert, wann ein Pool bei Zeitversatz dieselbe boolesche Eingabe erhält.

**KM-176 · SUF · Lernzustand bleibt unter Zeitversatz im Beobachtungsfenster gleich**

> Der diskrete Lernschritt liefert bei gleicher Quellenfolge und vollständig enthaltenen Ankünften denselben Zustand.

*Lean:* `Research.RecruitedNetwork.timed_run_eq_sources` · *Geltung:* Alle Anfangszustände, Zellprioritäten und endlichen Folgen vollständig erfasster Fenster. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-175 · *Status:* bewiesen

*NERVA:* Begrenzt den formalen Übergang von zeitgestempelten Ereignissen zum diskreten Modell.

**KM-177 · SUF · Erhalt der Teilreizabrufe unter zeitgestempeltem Weiterlernen**

> Sobald die ersten Fenster die zwei disjunkten Lernpaare erfassen, bleibt der Einzelreizabruf unter jeder endlichen beobachteten Folge erhalten.

*Lean:* `Research.RecruitedNetwork.covered_timed_recall_preserved` · *Geltung:* Diskretes 4×8×4-Modell mit Abgleich. Lernereignisse sind die Quellenmengen beobachteter Zeitfenster. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-170, KM-175 · *Status:* bewiesen

*NERVA:* Trennt die Garantie über beobachtete Folgeereignisse von der Entscheidung, welche Spike-Ankünfte ein reales Fenster erfasst.

**KM-178 · LAW · Direkte Berechnung des Gewichtsrests bei Depression**

> Der Abstand zur unteren Gewichtsgrenze nach einem reellen depressiven Schritt ist der vorherige Abstand multipliziert mit exp(delta/Abstand).

*Lean:* `Research.RecruitedRegulation.soft_update_down_residue` · *Geltung:* Weiche LTP/LTD-Aktualisierung für ein Gewicht oberhalb der unteren Schranke und negatives Delta. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die äquivalente numerische Restberechnung nahe der unteren Schranke.

**KM-179 · SUF · Summenbudget für synapsenlokale Depression**

> Der kumulierte Gewichtsverlust ist höchstens die Summe der negativen Lernbeiträge als positive Beträge.

*Lean:* `Research.RecruitedRegulation.fold_loss_bound` · *Geltung:* Einzelne Afferenz mit reeller weicher Aktualisierung bei beliebiger endlicher Folge vorzeichenbehafteter Lernbeiträge. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-178 · *Status:* bewiesen

*NERVA:* Liefert eine prüfbare Untergrenze für den Gewichtsrest.

**KM-180 · SUF · Maximaler Verlust bei begrenzter Dosis pro Aktualisierung**

> Bei begrenzter Depressionsdosis pro Schritt unterschreitet das Gewicht den Startwert minus Anzahl mal Höchstdosis nicht.

*Lean:* `Research.RecruitedRegulation.fold_loss_bound_of_uniform_dose` · *Geltung:* Reelle endliche Lernfolge mit Untergrenze für jeden angeforderten Lerndruck. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-179 · *Status:* bewiesen

*NERVA:* Ergibt die konservative Vergleichsgrenze für den nativen Dosisversuch.

**KM-181 · SUF · Reeller Gewichtsrest nach jeder endlichen Lernfolge**

> Ein Startgewicht strikt oberhalb der unteren Schranke bleibt nach jeder endlichen Folge weicher reeller Updates strikt oberhalb dieser Schranke.

*Lean:* `Research.RecruitedRegulation.fold_above_min` · *Geltung:* Isolierte reelle Gewichtsaktualisierung ohne Poolumverteilung und ohne strukturelle Entfernung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-178 · *Status:* bewiesen

*NERVA:* Gibt einen exakten Vergleich für native Unterläufe und Rundungseffekte.

**KM-182 · SUF · Selektiver Teilreizabruf nach einem reellen LTP/LTD-Block**

> Der alte Teilreizabruf bleibt nach lokalen reellen Gewichtsaktualisierungen erhalten, wenn stumme Afferenzen keinen positiven Beitrag erhalten.

*Lean:* `Research.RecruitedRegulation.covered_recall_after_local_weight_updates` · *Geltung:* Beide Schichten des 4×8×4-Modells nach Erwerb der disjunkten Paare und weiterer diskreter Lernfolge. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-170, KM-181 · *Status:* bewiesen

*NERVA:* Verbindet Gewichtsrest, Trägerinvarianz und nativen Abruf unter reeller Aktualisierung.

**KM-183 · SUF · Poolentscheidung bei vollständiger struktureller Sichtbarkeit**

> Wenn jede aktive Quelle bei jedem Ziel sichtbar ist, stimmt die lokale Poolentscheidung mit der Entscheidung bei vollständigen Ankünften überein.

*Lean:* `Research.RecruitedNetwork.visible_activity_eq_of_complete` · *Geltung:* Diskreter Pool mit lokaler Sichtbarkeitsmaske, Abgleich und fester Rangfolge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-168 · *Status:* bewiesen

*NERVA:* Gibt einen Übergang vom sparsamen Afferenzmodell zum vollständigen Ankunftsmodell.

**KM-184 · SUF · Einzelreizabruf trotz Entfernung stummer Afferenzen**

> Ein bereits verbundener Einzelreiz behält seinen Ausgang, wenn allein stumme Afferenzen entfernt werden und die Verarbeitung den bekannten Einzelzellzustand liefert.

*Lean:* `Research.RecruitedNetwork.visible_readout_singleton_eq` · *Geltung:* Beide Schichten des diskreten 4×8×4-Modells bei erhaltener positiver Unterstützung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-170, KM-183 · *Status:* bewiesen

*NERVA:* Erklärt stabile alte Teilabrufe trotz einer sparsamer werdenden Topologie.

**KM-185 · IMP · Pruning kann einen Reizbestandteil verbergen**

> Das Entfernen einer stummen Afferenz kann einen Mischreiz bei unveränderten positiven Gewichten in einen erkannten Einzelreiz verwandeln.

*Lean:* `Research.RecruitedNetwork.pruning_can_mask_novel_input` · *Geltung:* Gegenbeispiel eines lokalen Abgleichs mit gebildeter Zeile (0,1) und aktivem Mischreiz (0,2). · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-168, KM-183 · *Status:* bewiesen

*NERVA:* Begründet den Erhalt der Beobachtung an stummen Afferenzen, die einen Teiltreffer sperren.

**KM-186 · SUF · Lokales Gradbudget für atomare Entwicklung**

> Der Eingangsgrad bleibt unter der Grenze, wenn jede Wachstumsentscheidung höchstens das freie Budget nutzt und darauf nur Entfernungen folgen.

*Lean:* `Research.RecruitedNetwork.incoming_degree_bound` · *Geltung:* Gradrechnung für einen einzelnen Knoten und einen validierten atomaren Topologieblock. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Formuliert die prüfbare Kapazitätsgrenze der vorgeschlagenen lokalen Formation.

**KM-187 · SUF · Nutzenevidenz schützt eine Afferenz während einer Abklingphase**

> Wenn der abgeklungene Mindestrest einer lokalen Probe am Ende eines Intervalls die Pruning-Schwelle erreicht, unterschreitet die Nutzbarkeit sie während des Intervalls nicht.

*Lean:* `Research.RecruitedNetwork.veto_utility_above_threshold` · *Geltung:* Reelle Nutzengedächtnisgleichung bei einer lokalen Evidenzprobe und anschließend reinem Zerfall. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-185 · *Status:* bewiesen

*NERVA:* Bindet die Haltedauer einer stummen Beobachtungsafferenz an die vorhandene lokale Nutzengedächtnisgleichung.

**KM-188 · NEC · Ausgangskapazität für Paare und Mischreize**

> Selektiv abrufbare Paare und Mischreize benötigen zusammen mindestens so viele einzelne Ausgänge wie unterscheidbare Klassen.

*Lean:* `Research.RecruitedScaling.pair_and_mixture_output_budget` · *Geltung:* Endliche Klassensummen und native Einzelzellantworten, ohne Festlegung einer Zellzuordnung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Liefert eine unabhängige Kapazitätsgrenze für die Beobachtung im Skalierungsversuch.

**KM-189 · NEC · Mindestzahl positiver Kanten für zwei Teilreize je Pfad**

> Bei getrennten Verarbeitungszellen benötigen vollständige Pfade für zwei Teilreize mindestens drei positive Kanten je Klasse.

*Lean:* `Reference.FiniteReadout.positive_edge_count_lower_bound` · *Geltung:* Endliche Mengen von Vorwärtsverbindungen, ein eigener Verarbeitungszustand und zwei verschiedene Sensorquellen je Klasse. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-188 · *Status:* bewiesen

*NERVA:* Ermöglicht den Vergleich der gemessenen Kantenanzahl mit einem unabhängigen Mindestbedarf.

**KM-190 · NEC · Endliche Haltedauer einer unaufgefrischten Nutzenspur**

> Nach der aus dem maximalen Startnutzen 1 berechneten Kreuzungszeit liegt jede seitdem rein zerfallene Spur unter der Pruning-Schwelle.

*Lean:* `Research.RecruitedScaling.utility_below_threshold_after_upper_crossing` · *Geltung:* Reelle Exponentialdynamik, Nutzenspur höchstens 1 und positive Schwelle unter 1. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-187 · *Status:* bewiesen

*NERVA:* Trennt die endliche zeitliche Haltedauer von der Zahl verfügbarer Ausgangsneuronen.

**KM-191 · SUF · Beobachtete Nutzenspur bleibt bis zur Kreuzungszeit geschützt**

> Bis zur aus dem beobachteten Startnutzen berechneten Kreuzungszeit erreicht die Nutzenspur mindestens die Pruning-Schwelle.

*Lean:* `Research.RecruitedScaling.utility_above_threshold_before_crossing` · *Geltung:* Reeller Zerfall ohne neue Evidenz und Startnutzen oberhalb der positiven Schwelle. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-187, KM-190 · *Status:* bewiesen

*NERVA:* Bindet die experimentelle Wahl einer längeren lokalen Nutzenspur an einen überprüfbaren Zeithorizont.

**KM-192 · SUF · Gemeinsame Formation mit lokalem Gradbudget**

> Eine Formation schließt die Zeile unter allen aktiven Quellen oder lässt sie unverändert.

*Lean:* `Research.RecruitedInterleaving.close_complete_or_unchanged` · *Geltung:* Endliche Quellmengen und atomare Aufnahme der fehlenden Afferenzen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* KM-186 · *Status:* bewiesen

*NERVA:* Verhindert unvollständige Ergänzungen bei unzureichendem Platz.

**KM-193 · SUF · Exakte Formation einer kompatiblen Reservierung**

> Eine reservierte Zeile enthält nach bezahlbarer Formation genau die beobachteten Quellen, sofern ihre vorhandenen Afferenzen eine Teilmenge dieser Quellen sind.

*Lean:* `Research.RecruitedInterleaving.close_reserved` · *Geltung:* Endliche Quellmengen und eine Gradgrenze, die für alle aktiven Quellen ausreicht. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* KM-192 · *Status:* bewiesen

*NERVA:* Beschreibt die neu gebildete Beobachtungsstruktur einer freien Zeile.

**KM-194 · SUF · Inkompatibilität disjunkter Reservierungen**

> Eine nichtleere Afferenzmenge eines disjunkten früheren Reizes ist keine Teilmenge der aktiven Quellen.

*Lean:* `Research.RecruitedInterleaving.disjoint_reservation_unavailable` · *Geltung:* Disjunkte endliche Quellmengen und mindestens eine vorhandene Afferenz. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-193 · *Status:* bewiesen

*NERVA:* Die belegte Teilstruktur bleibt beim aktuellen Reiz von der freien Rekrutierung ausgeschlossen.

**KM-195 · IMP · Fragmentierte Zeile bei Einzelkantenbildung**

> Vier einzelne Afferenzen können das Budget von vier Eingängen ausschöpfen, während jede der vier beobachteten Zweiergruppen unvollständig bleibt.

*Lean:* `Research.RecruitedInterleaving.single_edge_fragmentation` · *Geltung:* Vier disjunkte Zweiergruppen mit je einer gebildeten Afferenz. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-186 · *Status:* bewiesen

*NERVA:* Belegt einen strukturellen Engpass bei der Einzelkantenbildung unter verschachtelter Exposition.

**KM-196 · SUF · Probezeit überbrückt den Wiederbesuchsabstand**

> Beginnt die unterschwellige Zeitmessung frühestens bei der Formation, schützt eine Probezeit oberhalb des Wiederbesuchsabstands die Kante bis zur nächsten Darbietung.

*Lean:* `Research.RecruitedInterleaving.probation_spans_revisit` · *Geltung:* Diskrete Zeit und Entfernung erst nach Erreichen der Pruning-Probezeit. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Macht die Voraussetzung für den Erhalt provisorischer Afferenzen bis zur ersten Verstärkung prüfbar.

**KM-197 · LAW · Lokale Beobachtung direkt nach dem jüngsten Spike**

> Beim jüngsten Spike ist eine frühere Quelle sichtbar genau dann, wenn ihr Abstand höchstens dem Minimum aus Fensterbreite und Altersgrenze entspricht.

*Lean:* `Research.RecruitedDevelopmentClock.visible_at_newest` · *Geltung:* Exakte diskrete Zeitstempel zweier Quellen in derselben Schicht. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bestimmt die tauglichen Quellen beim Spike-gesteuerten Auslöser.

**KM-198 · SUF · Gleiche Quellensichtbarkeit bis zum Ablauf der Altersgrenze**

> Bei gleichbleibendem jüngstem Spike und eingehaltenem Maximalalter ist die spätere Sichtbarkeit dieselbe wie beim jüngsten Spike.

*Lean:* `Research.RecruitedDevelopmentClock.visible_before_expiry` · *Geltung:* Ein fester Spike-Zeitstempel pro Quelle und eine beibehaltene rechte Fenstergrenze. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-197 · *Status:* bewiesen

*NERVA:* Beschreibt die Bedingung, unter der beide Auslöser dieselben Afferenzen betrachten.

**KM-199 · LAW · Zeitverschiebung der spike-gesteuerten Beobachtung**

> Eine gemeinsame Verschiebung aller beobachteten Zeitstempel erhält die lokale Sichtbarkeit.

*Lean:* `Research.RecruitedDevelopmentClock.visible_shift` · *Geltung:* Exakte diskrete Zeitstempel ohne Überlauf. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-197 · *Status:* bewiesen

*NERVA:* Schließt eine Abhängigkeit der Quellenauswahl von der absoluten Reizphase aus.

**KM-200 · SUF · Aufnahme am geschlossenen Fensterrand**

> Beim unmittelbaren Spike-Auslöser bleibt ein früherer Spike am Koinzidenzrand sichtbar, wenn das maximale Alter mindestens der Fensterbreite entspricht.

*Lean:* `Research.RecruitedDevelopmentClock.visible_at_closed_edge` · *Geltung:* Zwei Spikes mit exakt der Fensterbreite als Zeitabstand. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* KM-197 · *Status:* bewiesen

*NERVA:* Prüft die inklusive Grenze bei zeitversetzten Paaren.

**KM-201 · NEC · Ausschluss außerhalb des Koinzidenzfensters**

> Überschreitet der Abstand zum jüngsten Spike die Fensterbreite, bleibt die Quelle zu jedem Prüfzeitpunkt ausgeschlossen.

*Lean:* `Research.RecruitedDevelopmentClock.outside_window_remains_excluded` · *Geltung:* Fester jüngster Spike in einer Quellschicht und geschlossene Zeitgrenze. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* KM-197 · *Status:* bewiesen

*NERVA:* Begründet den Vergleich mit zeitlich getrennten Sensorspikes.

**KM-202 · NEC · Notwendige Beobachtung für den Ausschluss eines Zweierreizes**

> Ein Zweierreiz mit sichtbarer positiver Afferenz lässt sich durch den lokalen Abgleich nur ausschließen, wenn die andere Quelle sichtbar ist.

*Lean:* `Research.RecruitedNetwork.pair_veto_requires_observation` · *Geltung:* Zwei aktive Quellen, lokale Sichtmaske und die bestehende Regel Recognizes.covered. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-184, KM-185 · *Status:* bewiesen

*NERVA:* Ermittelt eine notwendige Kante zur Beobachtung eines überlappenden Reizes.

**KM-203 · NEC · Sechs Afferenzen für den eigenständigen Ausschluss aller Nachbarn**

> Eine Verarbeitungszelle braucht sechs sichtbare Afferenzen, wenn sie einen inneren Mischreiz über zwei positive Afferenzen erkennt und alle vier überlappenden Nachbarn selbst ausschließt.

*Lean:* `Research.RecruitedNetwork.interior_mixture_requires_six_afferents` · *Geltung:* Ein innerer Mischreiz einer Kette mit zwei alten Paaren und zwei benachbarten Mischreizen. Sechs verschiedene Quellen und der lokale Abgleich mit sichtbaren Ankünften. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-202 · *Status:* bewiesen

*NERVA:* Leitet die erhöhte Gradgrenze im gepaarten Rust-Vergleich aus den überlappenden Reizen ab.

**KM-204 · SUF · Vorrang bei mehr sichtbaren Stützquellen**

> Ein bereits akzeptierter Kandidat hat Vorrang, wenn sein aktueller Reiz von mehr verschiedenen positiven Quellen gestützt wird.

*Lean:* `Research.RecruitedPriority.stronger_evidence_preferred` · *Geltung:* Vergleich zweier akzeptierter Kandidaten nach Quellenzahl, Alter und festem Rang. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-202 · *Status:* bewiesen

*NERVA:* Ermöglicht den getrennten Vollreizabruf trotz einer älteren überlappenden Repräsentation.

**KM-205 · SUF · Frühere Stütze bei gleich vielen Quellen**

> Bei gleich vielen sichtbaren Stützquellen entscheidet der frühere Beginn der positiven Stütze unabhängig vom festen Rang.

*Lean:* `Research.RecruitedPriority.earlier_support_preferred` · *Geltung:* Zwei bereits akzeptierte Kandidaten mit gleicher Quellenzahl und verschiedenem Beginn der positiven Stütze. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-204 · *Status:* bewiesen

*NERVA:* Erhält den Vorrang eines früher gelernten Teilreizpfads bei gleich starker aktueller Evidenz.

**KM-206 · SUF · Vorrang eines etablierten Pfads im Pool**

> Ein akzeptierter früherer Pfad hat Vorrang im ganzen Pool, wenn seine Evidenzzahl mindestens so groß ist wie die jedes anderen Kandidaten.

*Lean:* `Research.RecruitedPriority.established_path_wins` · *Geltung:* Ein Kandidat mit früherem Beginn der positiven Stütze als alle anderen akzeptierten Kandidaten. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-204, KM-205 · *Status:* bewiesen

*NERVA:* Formuliert die Konkurrenzbedingung für den Erhalt eines alten Pfades bei weiteren Lernerfahrungen.

**KM-207 · IMP · Mehrdeutigkeit eines identischen Teilreizes**

> Ein identischer Hinweis kann unter deterministischer Einzelantwort höchstens einer von zwei unterschiedlichen Ausgabeklassen zugeordnet sein.

*Lean:* `Research.RecruitedPriority.shared_cue_cannot_select_two_classes` · *Geltung:* Ein festgehaltener Netzzustand, ein gemeinsamer Hinweis und verschiedene erwartete Ausgaben. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-188 · *Status:* bewiesen

*NERVA:* Begrenzt die mögliche Selektivität bei gemeinsam genutzten Eingängen und begründet getrennte Vollreizabfragen.

**KM-208 · LAW · Pruning-Frist als nächstes Periodenvielfaches**

> Die nach einem abgeschlossenen Batch berechnete Frist ist das nächste Vielfache der positiven Pruning-Periode.

*Lean:* `Research.RecruitedDevelopmentBatch.nextDeadline_eq_multiple` · *Geltung:* Exakte diskrete Zeitstempel ohne Überlauf und ganzzahlige Restrechnung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-196 · *Status:* bewiesen

*NERVA:* Bindet den nativen Pruning-Takt an die Simulationszeit.

**KM-209 · SUF · Nächste Strukturfrist liegt in der Zukunft**

> Nach einer fälligen Prüfung liegt die nächste Frist bei positiver Periode strikt hinter der aktuellen Zeit.

*Lean:* `Research.RecruitedDevelopmentBatch.nextDeadline_future` · *Geltung:* Diskrete Zeit und positive Periode. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-208 · *Status:* bewiesen

*NERVA:* Vermeidet weitere Prüfungen zur selben Frist nach einem verarbeiteten Batch.

**KM-210 · SUF · Keine Strukturentscheidung im stillen Batch vor Frist**

> Ein Batch mit Spikezahl null vor der nächsten Pruning-Frist fordert weder Formation noch Entfernung an.

*Lean:* `Research.RecruitedDevelopmentBatch.quiet_before_deadline` · *Geltung:* Auslöser des nativen Strukturcontrollers für einen abgeschlossenen Ereignisbatch. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-197, KM-209 · *Status:* bewiesen

*NERVA:* Hält Formation an Spike-Ereignisse und Pruning an fällige Zeitprüfungen gebunden.

**KM-211 · LAW · Pruning-Frist gilt einschließlich Randzeit**

> Ein abgeschlossener Batch auf der nächsten Frist löst die Pruning-Prüfung aus.

*Lean:* `Research.RecruitedDevelopmentBatch.pruning_due_at_boundary` · *Geltung:* Inklusive diskrete Fristprüfung bei beliebiger Spikezahl. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-208 · *Status:* bewiesen

*NERVA:* Legt die Grenzbehandlung des nativen Prüftermins fest.

**KM-212 · LAW · Strukturtakt bei verschiedenen Laufhorizonten**

> Bei identischer Folge abgeschlossener Batches ergibt zusammenhängende oder abschnittsweise Verarbeitung denselben Endzustand des Pruning-Takts.

*Lean:* `Research.RecruitedDevelopmentBatch.deadline_replay_append` · *Geltung:* Deterministische Faltung über dieselben Batchsignale in derselben Reihenfolge. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-208, KM-211 · *Status:* bewiesen

*NERVA:* Begründet die Unabhängigkeit des nativen Takts von den Laufgrenzen des Harness.

**KM-213 · NEC · Konsolidierung erfordert frühere Evidenz**

> Beim ersten Nutzensignal fehlt die frühere Bestätigung für den Wechsel der Zeitkonstante.

*Lean:* `Research.RecruitedConsolidation.first_sample_unconfirmed` · *Geltung:* Lokaler Zeitanker und Nutzenspur einer einzelnen Synapse. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-187 · *Status:* bewiesen

*NERVA:* Hält die erste Evidenz einer provisorischen Afferenz auf der schnellen Spur.

**KM-214 · NEC · Spätere Bestätigung setzt einen neuen Zeitstempel voraus**

> Hinweise zum selben Zeitstempel erfüllen die zeitliche Bestätigungsbedingung nicht.

*Lean:* `Research.RecruitedConsolidation.same_timestamp_unconfirmed` · *Geltung:* Exakte diskrete Zeitstempel in einem abgeschlossenen Ereignisbatch. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-213, KM-212 · *Status:* bewiesen

*NERVA:* Bindet den Wechsel der Zeitkonstante an wiederholte lokale Erfahrung.

**KM-215 · LAW · Wert am Zeitanker bleibt beim Ratenwechsel erhalten**

> Bei verstrichener Zeit null stimmen die Nutzenspuren für beide Zeitkonstanten überein.

*Lean:* `Research.RecruitedConsolidation.time_constant_change_at_anchor` · *Geltung:* Reelle Exponentialspur am gemeinsamen Zeitanker. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-187 · *Status:* bewiesen

*NERVA:* Verwendet den aktualisierten Wert als kontinuierlichen Anfang der neuen Abklingphase.

**KM-216 · SUF · Langsame Spur hält positive Nutzbarkeit länger**

> Bei nichtnegativem Startwert ist die langsamere Nutzenspur mindestens so groß wie die schnellere mit demselben Zeitanker.

*Lean:* `Research.RecruitedConsolidation.slower_decay_preserves_utility` · *Geltung:* Reiner passiver Zerfall seit einem gemeinsamen Zeitanker bei positiven geordneten Zeitkonstanten. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-215 · *Status:* bewiesen

*NERVA:* Erklärt den verlängerten Erhalt bestätigter Afferenzen.

**KM-217 · SUF · Erhaltshorizont aus einem Nutzbarkeitsmindestwert**

> Wenn der langsam abgeklungene Mindeststartwert am Ende einer Pause die Pruning-Schwelle erreicht, erreicht sie jede Spur mit mindestens diesem Startwert.

*Lean:* `Research.RecruitedConsolidation.passive_horizon_of_gate` · *Geltung:* Reelle Abklingphase seit einem gemeinsamen Anker mit unterer Schranke für den Startwert. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-191, KM-216 · *Status:* bewiesen

*NERVA:* Bindet die Wahl der langsamen Zeitkonstante an den geprüften Erhaltshorizont.

**KM-218 · SUF · Eindeutige Zuordnung über zwei Lernphasen**

> Selektive Antworten beider Phasen bilden gemeinsam eine selektive Zuordnung, wenn beide Phasen getrennte Ausgangsmengen belegen.

*Lean:* `Research.RecruitedLateLearning.selective_of_disjoint_phases` · *Geltung:* Zwei beobachtete endliche oder unendliche Reizklassen mit eindeutiger Einzelantwort je Reiz. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-188 · *Status:* bewiesen

*NERVA:* Präzisiert die Prüfung, ob eine spät erworbene Antwort einen früheren Ausgang wiederverwendet.

**KM-219 · NEC · Ausgangskapazität ohne Wiederverwendung alter Zuordnungen**

> Bei selektiven Antworten beider Phasen und ausgeschlossener Wiederverwendung belegen alte und neue Reize zusammen mindestens einen Ausgang je Reiz.

*Lean:* `Research.RecruitedLateLearning.historical_output_budget` · *Geltung:* Endliche Reizklassen und Ausgänge. Die alten Antworten werden beim anfänglichen Erwerb gemessen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-188, KM-218 · *Status:* bewiesen

*NERVA:* Begrenzt den späteren Erwerb unter Ausschluss historisch belegter Ausgänge auch bei zwischenzeitlichem Vergessen.

**KM-220 · SUF · Zeitlich vorauseilende Afferenz im lokalen Lernfenster**

> Eine zulässige Afferenz trifft vor dem nächsten Reiz und innerhalb des Paar-STDP-Fensters von dessen lokaler Antwort ein.

*Lean:* `Research.RecruitedForecast.arrival_precedes_observation_and_pairs` · *Geltung:* Ganzzahlige Zeitstempel bei gleicher Motorlatenz beider Reize und fester verzögerter Afferenz. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bindet den nativen Vorlauf und die lokale Lernmöglichkeit an messbare Verzögerungen.

**KM-221 · NEC · Existenzgrenze für einen lernbaren Vorlauf**

> Es gibt genau dann eine positive ganzzahlige Verzögerung mit Vorlauf und lokalem Paarabstand, wenn der Reizabstand größer als Motorlatenz plus ein Schritt und das Lernfenster größer als beide Antwortlatenzen plus ein Schritt ist.

*Lean:* `Research.RecruitedForecast.usable_delay_exists_iff` · *Geltung:* Diskrete Zeit mit streng positivem Leitungsschritt und exklusivem Ende des Paarfensters. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-220 · *Status:* bewiesen

*NERVA:* Identifiziert Konfigurationen, bei denen keine Wahl der Leitungsverzögerung für die untersuchte lokale Regel genügt.

**KM-222 · SUF · Zeitfenster der nativen Einzelreizprobe**

> Motorlatenz 500 µs, Kopierverzögerung 50 µs, Reizabstand 3650 µs, Lernfenster 800 µs und Leitungsverzögerung 3000 µs erfüllen die Zeitbedingungen.

*Lean:* `Research.RecruitedForecast.configured_delay_usable` · *Geltung:* Konkret konfigurierte synchrone Reizprobe. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-220, KM-221 · *Status:* bewiesen

*NERVA:* Legt die geprüfte Zeitkonfiguration als explizites Lean-Beispiel fest.

**KM-223 · NEC · Bestätigung verlangt einen späteren Zeitstempel**

> Eine zum selben Zeitstempel eintreffende Beobachtung bestätigt die Kandidatenankunft nicht.

*Lean:* `Research.RecruitedForecastAdaptation.same_time_cannot_confirm` · *Geltung:* Ganzzahlige Zeitstempel lokal empfangener Ereignisse. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-220 · *Status:* bewiesen

*NERVA:* Bindet die Bestätigung an eine nachfolgende Beobachtung.

**KM-224 · NEC · Abgelaufene Vorhersagespur ist nicht mehr bestätigbar**

> Eine Beobachtung zum Ende oder nach Ende des lokalen Zeitfensters kann die Kandidatenankunft nicht mehr bestätigen.

*Lean:* `Research.RecruitedForecastAdaptation.expired_arrival_cannot_confirm` · *Geltung:* Striktes Zeitfenster mit diskreten Ankunftszeiten. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-220, KM-223 · *Status:* bewiesen

*NERVA:* Begrenzt den Einfluss zeitlich entfernter Beobachtungen auf die Vorhersageafferenz.

**KM-225 · LAW · Weiche Depression beschränkt den nächsten Abstand zur Untergrenze**

> Bei maximalem Abstand C bleibt nach einem negativen Schritt d höchstens der vorherige Abstand multipliziert mit exp(-d/C) übrig.

*Lean:* `Research.RecruitedForecastAdaptation.remaining_le_scaled` · *Geltung:* Reelles Gewichtsupdate mit nichtnegativem verbleibendem Abstand und angeforderter Depression. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Liefert eine Kontraktionsschranke für eine unbestätigte Übergangsafferenz.

**KM-226 · SUF · Geometrische Schranke für wiederholte fehlende Bestätigung**

> Der Restabstand zur unteren Schranke bleibt nichtnegativ und liegt nach n gleichen Depressionsschritten höchstens bei C mal exp(-d/C) hoch n.

*Lean:* `Research.RecruitedForecastAdaptation.repeated_depression_bound` · *Geltung:* Reelle Iteration der weichen Depression an derselben Afferenz. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-225 · *Status:* bewiesen

*NERVA:* Erfasst die Abnahme über wiederholte unbestätigte Ankünfte.

**KM-227 · SUF · Unterdrückung eines alten Vorhersagepfads unter der Schwelle**

> Liegt die obere Schranke der Gewichtsspur unter der betrachteten Schwelle, liegt auch das tatsächliche reelle Gewicht darunter.

*Lean:* `Research.RecruitedForecastAdaptation.obsolete_weight_below_threshold` · *Geltung:* Reelle Synapsenspur nach wiederholten abgeschlossenen Depressionsereignissen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-226 · *Status:* bewiesen

*NERVA:* Gibt eine prüfbare hinreichende Bedingung für die Abschwächung veralteter Vorhersagen.

**KM-228 · LAW · Fester Abstand zweier nativer Einzelantworten**

> Zwei verschiedene Einzelzellantworten unterscheiden sich an genau zwei Koordinaten.

*Lean:* `Research.RecruitedGeneralization.distinct_motor_distance` · *Geltung:* Binärer Motorvektor mit genau einer aktiven Zelle je Antwort. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-188 · *Status:* bewiesen

*NERVA:* Legt die absolute Hamming-Marge für den Generalisierungstest fest.

**KM-229 · IMP · Stille liefert keine Generalisierungsmarge**

> Ein vollständig stummer Motorvektor hat Abstand eins zu jeder Einzelzellantwort.

*Lean:* `Research.RecruitedGeneralization.silence_motor_distance` · *Geltung:* Stummer binärer Vektor und native Einzelzellantwort. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-228 · *Status:* bewiesen

*NERVA:* Schließt eine Gleichsetzung der stummen Ausgabe mit selektiver Generalisierung aus.

**KM-230 · SUF · Ungezeigte Zeitabstände können den nativen Ausgang erhalten**

> Ankünfte derselben zwei Quellen innerhalb des geschlossenen Beobachtungsfensters liefern denselben Ausgang wie der entsprechende diskrete Vollreiz.

*Lean:* `Research.RecruitedGeneralization.within_window_motor_transfer` · *Geltung:* Diskreter Abgleich mit gegebenem Fensterstart und unverändertem Zustand. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet den Vergleich der zurückgehaltenen Zeitvarianten innerhalb des Fensters.

**KM-231 · NEC · Ein beobachtetes Paar benötigt gemeinsame Stütze**

> Eine positive Ankunftsmenge ohne beide Quellen kann die gemeinsame Beobachtung beider Quellen nicht abdecken.

*Lean:* `Research.RecruitedGeneralization.reject_pair_without_joint_support` · *Geltung:* Endliche Mengen sichtbarer Quellen desselben Pools. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Präzisiert die Abweisung einer neuen Kombination aus zwei im Pool sichtbaren Quellen.

**KM-232 · SUF · Eine gestützte Einzelquelle erfüllt die Abdeckung**

> Die Abdeckung einer beobachteten Einzelquelle bleibt erfüllt, wenn die Quelle positiv vertreten ist.

*Lean:* `Research.RecruitedGeneralization.covered_singleton_accepted` · *Geltung:* Einzelne sichtbare Quelle und endliche positive Ankunftsmenge. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-231 · *Status:* bewiesen

*NERVA:* Erhält die Möglichkeit des Teilreizabrufs bei der gemeinsamen Quellenabdeckung.

**KM-233 · SUF · Formaler Generalisierungszeuge mit ungezeigtem Teilreiz**

> Das diskrete rekrutierte Netz erfüllt G6 an einem festen nativen Ausgang mit Marge eins und ungezeigtem Teilreiz.

*Lean:* `Research.RecruitedGeneralization.g6_unseen_partial_cue` · *Geltung:* Diskretes 4×8×4-Netz nach zwei disjunkten Paaren mit fester Zellpriorität und demselben erreichbaren Auswertungszustand. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-161 · *Status:* bewiesen

*NERVA:* Liefert einen konstruktiven Zeugen für die Existenz von Generalisierung bei lokal erlernten Gewichten.

**KM-234 · SUF · Zwei disjunkte Stützen geben gemeinsam zwei Antworten**

> Sind zwei nichtleere Stützen disjunkt und bilden die gesamte Beobachtung, aktiviert die Abdeckungsregel beide.

*Lean:* `Research.RecruitedRecombination.two_disjoint_supports_activate_both` · *Geltung:* Zwei Kandidaten in einem Pool mit endlichen Quellenmengen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Formuliert die hinreichende Bedingung für die gleichzeitige Rekombination.

**KM-235 · NEC · Eine unbelegte beobachtete Quelle unterdrückt die Kombination**

> Eine vollständige erste Stütze und eine weitere Quelle ohne vollständige zweite Stütze liefern keine kombinierte Antwort.

*Lean:* `Research.RecruitedRecombination.uncovered_source_rejects_combination` · *Geltung:* Zwei Kandidaten mit einer überzähligen beobachteten Quelle. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-234 · *Status:* bewiesen

*NERVA:* Legt ein Kontrollkriterium für unvollständige Kombinationen fest.

**KM-236 · IMP · Ein Einzelsieger-Ausgang verfehlt die Summe zweier Antworten**

> Eine kombinierte Antwortzahl von höchstens eins weicht von der Summe zweier Einzelantworten um mindestens eins ab.

*Lean:* `Research.RecruitedRecombination.single_winner_cannot_sum` · *Geltung:* Skalarer Ausgabewert als Zahl aktiver Motorzellen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die Kontrolle mit Mehrfachauswahl nur in der Verarbeitungsschicht.

**KM-237 · LAW · Überlappende Stütze kann eine mögliche Abdeckung blockieren**

> Eine priorisierte Stütze aus je einer Quelle zweier disjunkter Paare kann die zulässige Abdeckung der vier Quellen blockieren.

*Lean:* `Research.RecruitedRecombination.greedy_overlap_counterexample` · *Geltung:* Vier Quellen und eine geordnete Liste von zwei beziehungsweise drei Kandidaten. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-234 · *Status:* bewiesen

*NERVA:* Grenzt die Geltung der lokalen Prioritätenregel bei überlappenden Erfahrungen ab.

**KM-238 · SUF · Formaler G7-Zeuge mit ungezeigtem kombinierten Reiz**

> Ein reduzierter Pool erfüllt G7 mit Fehler null und Trennmarge eins für zwei separat erworbene disjunkte Reize.

*Lean:* `Research.RecruitedRecombination.g7_disjoint_volleys` · *Geltung:* Vier Quellen und zwei lokal belegte Plätze. Der kombinierte Reiz wurde vorher nie gezeigt. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* KM-234 · *Status:* bewiesen

*NERVA:* Belegt die Existenz exakter Superposition bei lokaler Belegung.

**KM-239 · IMP · Fehlergrenze bei identischer Vorhersage**

> Zwei Ziele mit demselben skalaren Vorhersagewert haben bei Fehlertoleranz err einen Abstand von höchstens 2 · err.

*Lean:* `Research.RecruitedContextPrediction.shared_readout_error_bound` · *Geltung:* Reelle Zielwerte und deterministischer skalarer Ausgang. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der aktuelle Reiz allein kann verschiedene kontextabhängige Folgen unter dieser Fehlerschranke nicht vorhersagen.

**KM-240 · SUF · Zwei beschränkte Afferenzen können gemeinsam auslösen**

> Die Gewichtsobergrenze liegt unter der Schwelle. Jede der beiden Afferenzen bleibt einzeln darunter und ihre Summe erreicht die Schwelle.

*Lean:* `Research.RecruitedContextPrediction.both_afferents_needed` · *Geltung:* Zwei Impulse ohne zusätzliche gespeicherte Membranspannung. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beschreibt die Schwellenbedingung der beiden zeitlich abgestimmten Pfade.

**KM-241 · LAW · Verzögerte Pfade synchronisieren zwei Reize**

> Ein längerer Pfad mit zusätzlicher Verzögerung um ein Reizintervall trifft mit dem kurzen Pfad des nächsten Reizes zusammen.

*Lean:* `Research.RecruitedContextPrediction.two_delay_paths_align` · *Geltung:* Gleiche Motorlatenz und fester Abstand zwischen Reizen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-220 · *Status:* bewiesen

*NERVA:* Bestimmt, wann ältere und aktuelle Aktivität gemeinsam vor der nächsten Eingabe ankommen.

**KM-242 · SUF · Lokal gelernte Kontextfolgen haben exakte Vorhersagen**

> Nach vier beobachteten Folgen geben zwei an jeder Zielzelle erworbene Stützen je Kontext exakt den erwarteten Folgereiz aus.

*Lean:* `Research.RecruitedContextPrediction.four_contextual_predictions_exact` · *Geltung:* Zwei Kontextreize, zwei aktuelle Reize und vier getrennte Folgereize im diskreten Modell. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-240, KM-241 · *Status:* bewiesen

*NERVA:* Erzeugt verschiedene Vorhersagen für denselben aktuellen Reiz in unterschiedlichen Kontexten.

**KM-243 · NEC · Ein allein gezeigter Kontextreiz gibt keine Vorhersage aus**

> Wird nur einer der beiden Reize gezeigt, bleibt die Vorhersage im reduzierten Modell null.

*Lean:* `Research.RecruitedContextPrediction.context_ablations_silent` · *Geltung:* Isolierte ältere und jüngere Eingabe nach denselben vier Lernfolgen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-242 · *Status:* bewiesen

*NERVA:* Gibt ein Gegenkriterium zur Erklärung durch einen einzelnen Hinweisreiz.

**KM-244 · SUF · G4-Zeugen für vier lokal gelernte Folgen**

> Jede beobachtete Folge erfüllt G4 mit Toleranz eins und Trennmarge vier. Nach den beiden Kontextreizen ist der Fehler null.

*Lean:* `Research.RecruitedContextPrediction.g4_after_local_context_learning` · *Geltung:* Erreichbarer Lernzustand und feste Messskala für acht diskrete Reize. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-242 · *Status:* bewiesen

*NERVA:* Beweist das formale Vorhersageziel für mehrere Folgen mit gemeinsamem aktuellen Reiz.

**KM-245 · SUF · Vorhersage und Zeittransfer im selben System**

> Dasselbe gelernte System erfüllt G4 mit Fehlertoleranz eins und G6 mit Trennmarge vier bei einer ungezeigten zeitlichen Verschiebung.

*Lean:* `Research.RecruitedContextPrediction.joint_context_prediction_generalization` · *Geltung:* Diskretes Zeitfenster und zwei lokal gespeicherte Quellstützen am Ziel. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-244 · *Status:* bewiesen

*NERVA:* Belegt die formale Kopplung von Vorhersage und Generalisierung.

**KM-246 · LAW · Quellzeitindex entspricht der strikten Bestätigung**

> Das geschlossene Intervall im Quellzeitindex erfasst genau die Impulse, deren verzögerte Ankunft im strikten Bestätigungsfenster liegt.

*Lean:* `Research.RecruitedForecastGrowth.source_range_iff_confirmation` · *Geltung:* Ganzzahlige Zeit, Verzögerung kleiner als Beobachtungszeit und Fenster von mindestens zwei Zeitschritten. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-223, KM-224 · *Status:* bewiesen

*NERVA:* Erlaubt lokal bestätigte Bildung auch vor der Existenz des betreffenden Kontakts.

**KM-247 · SUF · Einfügen erhält die Kontaktquote**

> Eine neue Quelle wird bei freier Quote als einzelner Kontakt eingetragen. Die Quote bleibt erfüllt.

*Lean:* `Research.RecruitedForecastGrowth.single_admission_preserves_quota` · *Geltung:* Endliche Menge vorhandener Quellen an einem Ziel für dieselbe Verzögerung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Legt die lokale Prüfvorschrift beim Einfügen fest.

**KM-248 · LAW · Wiederholte Einfügung erhält die Quote**

> Eine Folge von Quellauswahlen wahrt die Quote, wenn die Ausgangsmenge die Quote wahrt.

*Lean:* `Research.RecruitedForecastGrowth.repeated_admission_preserves_quota` · *Geltung:* Endliche Liste von Quellereignissen und feste Quote. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-247 · *Status:* bewiesen

*NERVA:* Begrenzt die Anzahl der gespeicherten Kandidaten während weiteren Lernens.

**KM-249 · SUF · Kontaktbudget wächst linear in der Zielzahl**

> Die Anzahl der Kandidaten ist höchstens Zielzahl mal Anzahl der Verzögerungen mal Quote je Ziel und Verzögerung.

*Lean:* `Research.RecruitedForecastGrowth.candidate_contact_budget` · *Geltung:* Endliche Ziel- und Verzögerungsmengen sowie dieselbe lokale Obergrenze. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-248 · *Status:* bewiesen

*NERVA:* Gibt eine strukturelle Obergrenze für die dünn besetzte Vorhersageschicht.

**KM-250 · LAW · Unbestätigte Nullgewichte bleiben null**

> Aus Gewicht null ergibt jede Anzahl aufeinanderfolgender unbestätigter Ankünfte wieder Gewicht null.

*Lean:* `Research.RecruitedForecastGrowth.only_unconfirmed_keeps_zero` · *Geltung:* Reelle weiche Gewichtsänderung mit unterer Schranke null. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-226 · *Status:* bewiesen

*NERVA:* Erklärt, warum vorab angelegte Kandidaten ohne Bestätigung keine positive Vorhersage tragen.

**KM-252 · LAW · Geänderter Kandidat beginnt eine neue Konkurrenzspur**

> Eine abweichende Beobachtung mit einer anderen Quelle startet ihren eigenen Zähler bei eins.

*Lean:* `Research.RecruitedForecastReplacement.different_challenger_restarts` · *Geltung:* Ein beobachteter Zielkontakt und zwei verschiedene zulässige Quellidentitäten. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-246 · *Status:* bewiesen

*NERVA:* Verhindert, dass wechselnde einzelne Hinweise denselben Bestandskontakt verdrängen.

**KM-253 · LAW · Bestätigung löscht die Konkurrenzspur**

> Eine Bestätigung des Bestandskontakts beendet seine offene Konkurrenzspur.

*Lean:* `Research.RecruitedForecastReplacement.confirmation_resets` · *Geltung:* Eine lokale Beobachtung mit passender Ankunft des Bestandskontakts. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-246 · *Status:* bewiesen

*NERVA:* Erhält einen Pfad, der beim lokalen Folgereiz weiterhin wirksam ist.

**KM-254 · SUF · Gleiche abweichende Beobachtungen bauen Evidenz auf**

> Aufeinanderfolgende Beobachtungen für dieselbe Alternative erhöhen ihren Zähler auf die genaue Beobachtungszahl.

*Lean:* `Research.RecruitedForecastReplacement.repeated_challenger_counts` · *Geltung:* Ein Bestandskontakt ohne Bestätigung und eine gleichbleibende Alternative. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-252, KM-253 · *Status:* bewiesen

*NERVA:* Legt die Bedingung für Ersatz bei fortgesetzter Änderung fest.

**KM-255 · LAW · Austausch lässt die Kontaktquote unverändert**

> Das Entfernen eines vorhandenen Kontakts und Einfügen einer neuen Quelle bewahrt die Kardinalität.

*Lean:* `Research.RecruitedForecastReplacement.full_replacement_preserves_quota` · *Geltung:* Endliche Quellenmenge an einem Ziel und einer Verzögerung, frische Alternative. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-249 · *Status:* bewiesen

*NERVA:* Ermöglicht strukturelles Umlernen bei bereits ausgeschöpfter Quote.

**KM-256 · LAW · Stille erhöht die lokale Evidenz nicht**

> Ohne Beobachtung bleibt der Zustand einer offenen Konkurrenzspur erhalten.

*Lean:* `Research.RecruitedForecastReplacement.silence_preserves_evidence` · *Geltung:* Diskreter Zustand zwischen lokalen Beobachtungsereignissen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-254 · *Status:* bewiesen

*NERVA:* Verhindert strukturelles Umlernen allein aufgrund einer Reizpause.

**KM-257 · LAW · Ein lokaler Ersatz erhält andere Pfade**

> Der Ersatz eines langen Pfads ändert weder kurze Pfade noch lange Pfade an anderen Zielzellen.

*Lean:* `Research.RecruitedForecastReplacement.replacement_preserves_other_paths` · *Geltung:* Je ein langer und kurzer Pfad pro Ziel im diskreten Modell. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-255 · *Status:* bewiesen

*NERVA:* Präzisiert den Erhalt der anderen Kontaktidentitäten bei selektivem Umlernen.

**KM-258 · LAW · Eine exklusive Quelle hat genau einen Kandidaten**

> Unter den zulässigen Zellen stützt genau eine Zelle die Quelle, wenn jede stützende Zelle mit ihr übereinstimmt.

*Lean:* `Research.RecruitedUniqueCover.private_source_iff_one_candidate` · *Geltung:* Endliche Kandidatenmenge und eine gegebene beobachtete Quelle. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbindet die Beobachtung einer exklusiven Quelle mit der Besitzerzählung im Pool.

**KM-259 · NEC · Jede Abdeckung enthält die erzwungenen Zellen**

> Jede vollständige Auswahl innerhalb der zulässigen Kandidaten enthält die Zellen mit mindestens einer exklusiven Quelle.

*Lean:* `Research.RecruitedUniqueCover.forced_cell_in_every_cover` · *Geltung:* Endliche Quellmengen und vollständig beobachtete Stützen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-258 · *Status:* bewiesen

*NERVA:* Beweist die notwendige Auswahl aus lokalen Besitzern.

**KM-260 · SUF · Eine vollständige erzwungene Abdeckung ist eindeutig**

> Decken die erzwungenen Zellen alle beobachteten Quellen ab, ist ihre Auswahl die einzige irredundante Abdeckung.

*Lean:* `Research.RecruitedUniqueCover.forced_cover_is_unique_irredundant` · *Geltung:* Irredundanz über echte Teilmengen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-259 · *Status:* bewiesen

*NERVA:* Erlaubt ein gemeinsames Auslösen ohne willkürliche Auswahl zwischen Kandidaten.

**KM-261 · LAW · Eindeutigkeit entspricht vollständiger erzwungener Abdeckung**

> Genau dann gibt es eine einzige irredundante Abdeckung, wenn die erzwungenen Zellen zusammen alle beobachteten Quellen abdecken.

*Lean:* `Research.RecruitedUniqueCover.unique_irredundant_iff_forced_cover` · *Geltung:* Beliebige endliche Kandidatenfamilie und sichtbare Quellmenge. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-259, KM-260 · *Status:* bewiesen

*NERVA:* Begründet die Zählregel sowie die Unterdrückung mehrdeutiger und unvollständiger Eingaben.

**KM-262 · LAW · Gemeinsame Quelle erlaubt eindeutige Rekombination**

> Zwei Paarstützen mit gemeinsamer Quelle werden zusammen ausgewählt. Die dritte Paarstütze über dieselben drei Eingänge macht die Auswahl mehrdeutig.

*Lean:* `Research.RecruitedUniqueCover.shared_source_selection` · *Geltung:* Drei Quellen und zwei beziehungsweise drei vollständig sichtbare Zweierstützen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-261 · *Status:* bewiesen

*NERVA:* Erfasst das Zusammenwirken zweier gelernter Muster sowie die Dreieckskontrolle.

**KM-263 · LAW · Entbehrliche Brücke wird übergangen**

> Die äußeren Stützen einer Viererkette decken die Eingabe eindeutig ab. Die mittlere Stütze bleibt ungewählt.

*Lean:* `Research.RecruitedUniqueCover.redundant_bridge_is_omitted` · *Geltung:* Vier Quellen und drei vollständig beobachtete Stützen in einer Kette. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-237, KM-261 · *Status:* bewiesen

*NERVA:* Behebt die zuvor nachgewiesene Blockade durch priorisierte Überlappung.

**KM-264 · SUF · G7-Zeuge für zwei Reize mit gemeinsamer Quelle**

> Ein reduzierter Pool erfüllt G7 mit Fehler null und Trennmarge eins für zwei getrennt gelernte Reize mit gemeinsamer Eingangsquelle.

*Lean:* `Research.RecruitedUniqueCover.g7_overlapping_volleys` · *Geltung:* Drei Quellen, zwei lokal belegte Plätze und gemeinsamer ungezeigter Dreierreiz. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-238, KM-262 · *Status:* bewiesen

*NERVA:* Belegt die exakte Superposition überlappender Gedächtnisinhalte im geprüften Modell.

**KM-266 · LAW · Vollständige Stütze erfordert ihren Kontext**

> Eine kontextgebundene Stütze ist genau dann vollständig, wenn alle ihre Nutzquellen und ihre Kontextquelle anwesend sind.

*Lean:* `Research.RecruitedContextualCover.eligible_in_context_iff` · *Geltung:* Disjunkte Quellkoordinaten für Nutzreiz und Kontext. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-261 · *Status:* bewiesen

*NERVA:* Begründet den Ausschluss einer mit einem anderen Kontext erworbenen Zelle.

**KM-267 · NEC · Fehlender Kontext lässt die Stütze unvollständig**

> Ohne beobachtete Kontextquelle kann keine kontextgebundene Stütze vollständig sein.

*Lean:* `Research.RecruitedContextualCover.without_prefix_no_contextual_support` · *Geltung:* Eine oder mehrere gespeicherte Stützen mit jeweils einer Kontextquelle. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination · *Hängt ab von:* KM-266 · *Status:* bewiesen

*NERVA:* Erfasst die selektive Abweisung eines unvollständigen Abrufreizes.

**KM-268 · SUF · Beschränkter Zeitversatz passt ins Koinzidenzfenster**

> Nutzreizdauer und maximaler Versatz der Kontextquelle begrenzen die gemeinsame Ankunftsspanne.

*Lean:* `Research.RecruitedContextualCover.jitter_fits_coincidence_window` · *Geltung:* Geordnete erste und letzte Ankunft des Nutzreizes und symmetrische Schranke für den Versatz des Relais. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination · *Hängt ab von:* KM-266 · *Status:* bewiesen

*NERVA:* Verbindet Zeitvariation mit vollständiger Beobachtung im Koinzidenzfenster.

**KM-269 · LAW · Kontext unterscheidet zwei Rekombinationen derselben Eingabe**

> Vier kontextgebundene Lernereignisse ergeben zwei verschiedene eindeutige Antworten auf denselben Dreierreiz.

*Lean:* `Research.RecruitedContextualCover.context_refines_ambiguous_payload` · *Geltung:* Drei Nutzquellen, zwei erworbene Kontextquellen und vier überlappende Paarmuster. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-262, KM-266 · *Status:* bewiesen

*NERVA:* Zeigt die Auswahl zweier gelernten Teilantworten per früherem Reiz.

**KM-270 · LAW · Unvollständige oder konkurrierende Kontextreize bleiben stumm**

> Fehlender, ungesehener oder gleichzeitig konkurrierender Kontext sowie ein Präfix allein lassen die Ausgabe stumm.

*Lean:* `Research.RecruitedContextualCover.incomplete_or_competing_cues_are_silent` · *Geltung:* Vier gelernte kontextgebundene Stützen im reduzierten Modell. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-267, KM-269 · *Status:* bewiesen

*NERVA:* Erklärt die definierten Negativkontrollen der vollständigen Abdeckung.

**KM-271 · IMP · Ein fester Nutzreiz-Ausleser kann beide Antworten nicht liefern**

> Jede feste Funktion desselben Nutzreizes verfehlt mindestens eines der beiden geforderten kontextabhängigen Ergebnisse.

*Lean:* `Research.RecruitedContextualCover.fixed_payload_readout_cannot_reproduce_both_contexts` · *Geltung:* Derselbe gespeicherte Zustand und zwei verschiedene Kontextreize. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-269 · *Status:* bewiesen

*NERVA:* Formuliert, warum eine zustandsabhängige Antwort auf denselben sensorischen Nutzreiz nötig ist.

**KM-272 · LAW · Ein breiterer Reiz belegt keinen weiteren Platz**

> Eine Quellmenge oberhalb der Erwerbsgröße verändert die gespeicherten Einzelstützen nicht.

*Lean:* `Research.RecruitedContinualCover.wide_volley_does_not_reserve_slot` · *Geltung:* Abgeschlossene lokale Koinzidenzfenster und feste Erwerbsgröße. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-269 · *Status:* bewiesen

*NERVA:* Erhält freie Plätze für Einzelerfahrungen, während breitere Reize abgerufen werden.

**KM-273 · LAW · Eine späte Quelle kann vorzeitigen Erwerb verhindern**

> Eine weitere verschiedene Quelle lässt einen vorläufig passenden Reiz über die Erwerbsgröße wachsen und verhindert die Reservierung.

*Lean:* `Research.RecruitedContinualCover.late_source_prevents_premature_reservation` · *Geltung:* Ein beobachteter Teilreiz mit freier Kapazität und eine weitere Quelle im selben Fenster. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-272 · *Status:* bewiesen

*NERVA:* Begründet, warum die Strukturentwicklung das Ende des Koinzidenzfensters abwartet.

**KM-274 · LAW · Neue Bestätigung erhält die alten Stützen**

> Die frühere Liste bleibt Präfix der Liste nach lokaler Bestätigung.

*Lean:* `Research.RecruitedContinualCover.confirmation_preserves_old_supports` · *Geltung:* Erwerb in freien Plätzen ohne Pruning im reduzierten Modell. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-272 · *Status:* bewiesen

*NERVA:* Isoliert die Erhaltung alter Stützen durch die Bestätigungsregel.

**KM-275 · LAW · Eine beim Abruf unvollständige neue Stütze verändert die Auswahl nicht**

> Wird einem Speicher eine Stütze hinzugefügt, deren Quellenmenge nicht vollständig im Reiz liegt, bleibt seine Auswahl gleich.

*Lean:* `Research.RecruitedContinualCover.unrelated_support_preserves_selection` · *Geltung:* Beliebige endliche beobachtete Quellenmenge und vollständige Stützenwahl. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-261, KM-266 · *Status:* bewiesen

*NERVA:* Verbindet isolierte Bestätigung und Erhalt des Abrufs früher gelernter Erfahrungen.

**KM-276 · SUF · Weiterlernen vervollständigt B bei erhaltenem A-Abruf**

> Das reduzierte Modell erwirbt die fehlende B-Stütze bei erhaltenem A-Abruf und gibt anschließend beide B-Stützen gemeinsam aus.

*Lean:* `Research.RecruitedContinualCover.live_context_acquisition_and_preservation` · *Geltung:* Zwei Kontexte, drei ursprüngliche Stützen und ein freier Platz. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-269, KM-272, KM-274, KM-275 · *Status:* bewiesen

*NERVA:* Belegt eine kontrollierte Verbindung von kontinuierlichem Lernen und Rekombination.

**KM-277 · LAW · Ein Austausch erhält die Größe der Stütze**

> Wenn bei zwei Stützen auf jeder Seite genau eine Quelle fehlt, besitzen beide dieselbe Anzahl an Quellen.

*Lean:* `Research.RecruitedSaturatedCover.one_exchange_preserves_degree` · *Geltung:* Endliche Quellmengen für einen belegten Platz. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-274 · *Status:* bewiesen

*NERVA:* Begründet den Erhalt der Kontaktzahl bei Umschreibung eines belegten Platzes.

**KM-278 · LAW · Wiederholte übereinstimmende Fenster zählen weiter**

> Ein Lauf gleichartiger Beobachtungen erhöht den lokalen Zähler genau um die Zahl dieser Fenster.

*Lean:* `Research.RecruitedSaturatedCover.matching_windows_accumulate` · *Geltung:* Ein abwesender Kontakt und eine feste alternative Quelle. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-254 · *Status:* bewiesen

*NERVA:* Bestimmt die Zahl koinzidenter Wiederholungen vor dem Austausch.

**KM-279 · LAW · Erneute alte Erfahrung löscht den Ausreißer**

> Die Rückkehr des alten Reizes löscht die vorherige Evidenz. Zwei weitere übereinstimmende Fenster ergeben anschließend genau Evidenz zwei.

*Lean:* `Research.RecruitedSaturatedCover.incumbent_resets_outlier` · *Geltung:* Lokaler Zähler für einen Austausch und ein dazwischenliegendes unabhängiges Fenster. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-278 · *Status:* bewiesen

*NERVA:* Verhindert, dass eine durch den alten Reiz unterbrochene Folge vorzeitig einen Kontakt verdrängt.

**KM-280 · SUF · Wechsel und Rückwechsel bestimmen denselben Platz**

> Der Wechsel und sein Rückwechsel wählen jeweils die eindeutige kontextgebundene Stütze und erhalten die drei anderen Plätze.

*Lean:* `Research.RecruitedSaturatedCover.reversible_exchange_has_unique_slot` · *Geltung:* Vier belegte Stützen, fünf Nutzquellen und zwei Präfixe. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-266, KM-277 · *Status:* bewiesen

*NERVA:* Belegt die selektive Änderung und Wiederherstellung derselben lokalen Assoziation.

**KM-281 · LAW · Mehrdeutige Umschreibung bleibt aus**

> Passen zwei belegte Stützen zum gleichen einstelligen Austausch, gibt der Selektor keinen Austausch zurück.

*Lean:* `Research.RecruitedSaturatedCover.ambiguous_exchange_abstains` · *Geltung:* Kontrollreiz in einem vollen reduzierten Pool. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-277, KM-280 · *Status:* bewiesen

*NERVA:* Vermeidet die Verdrängung eines von zwei gleichberechtigten Gedächtnisplätzen.

**KM-282 · SUF · Andere Rekombinationen bleiben nach dem Austausch erhalten**

> A behält seine beiden Antworten. B gibt beide passenden Teile für die neue Kombination aus und weist die ersetzte gemeinsame Eingabe ab.

*Lean:* `Research.RecruitedSaturatedCover.replacement_preserves_other_joint_recall` · *Geltung:* Ein bestätigter Austausch bei vier belegten Stützen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-269, KM-275, KM-280 · *Status:* bewiesen

*NERVA:* Prüft Abruf und Interferenzbegrenzung nach bestätigtem Umlernen.

**KM-283 · LAW · Sammelstornierung entspricht einzelnen Stornierungen**

> Einzelne Stornierungen und ein gemeinsamer Filter behalten dieselbe Ereignisfolge.

*Lean:* `Research.RecruitedPoolScaling.batch_equals_individual` · *Geltung:* Geordnete Folge aus Ankünften mit Kontakt-ID und anderen Ereignissen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-277 · *Status:* bewiesen

*NERVA:* Begründet die gemeinsame Stornierung nach mehreren Kontaktwechseln in derselben Transaktion.

**KM-284 · LAW · Externe Ereignisse bleiben bei Kontaktwechsel erhalten**

> Ein Ereignis ohne zugeordnete Kontakt-ID wird durch eine Kontaktstornierung nicht entfernt.

*Lean:* `Research.RecruitedPoolScaling.external_event_is_retained` · *Geltung:* Abstrakte Ereignisfolge mit optionaler Kontakt-ID. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-283 · *Status:* bewiesen

*NERVA:* Erhält externe Reize und lokale Taktsignale bei der Strukturtransaktion.

**KM-285 · LAW · Ankünfte auf erhaltenen Kontakten bleiben im Fahrplan**

> Ein geplantes Ereignis auf einem unberührten Kontakt bleibt nach der Stornierung in der Ereignisfolge.

*Lean:* `Research.RecruitedPoolScaling.untouched_arrival_is_retained` · *Geltung:* Abstrakte Ereignisfolge und bekannte Menge abgelöster Kontakt-IDs. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-283 · *Status:* bewiesen

*NERVA:* Erhält bereits unterwegs befindliche Spikes auf unberührten Pfaden.

**KM-286 · LAW · Stornierung erhält die Reihenfolge der verbleibenden Ereignisse**

> Die nach der Stornierung erhaltenen Ereignisse bilden eine Teilfolge in derselben Reihenfolge.

*Lean:* `Research.RecruitedPoolScaling.cancellation_preserves_queue_order` · *Geltung:* Geordnete Ereignisfolge vor Verarbeitung der nächsten Zeitpunkte. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-283 · *Status:* bewiesen

*NERVA:* Bewahrt die Einfügereihenfolge bei gemeinsamen Zeitstempeln.

**KM-287 · LAW · Unabhängige Pools sehen ihre eigene Reizfolge**

> Jeder Pool erreicht denselben Zustand wie unter der auf ihn projizierten Reizfolge.

*Lean:* `Research.RecruitedPoolScaling.run_projects_to_each_domain` · *Geltung:* Produktzustand mit strukturell unabhängigen lokalen Komponenten. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-282 · *Status:* bewiesen

*NERVA:* Begründet einen replizierten Lasttest für viele lokale Schaltkreise ohne Querpfade.

**KM-288 · LAW · Gleiche lokale Reihenfolgen bestimmen denselben Endzustand**

> Zwei globale Folgen mit identischer Projektion pro Pool ergeben denselben Produktzustand.

*Lean:* `Research.RecruitedPoolScaling.equal_local_streams_give_equal_state` · *Geltung:* Unabhängige Poolzustände mit identischen lokalen Ereignisfolgen und demselben Anfangszustand. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-287 · *Status:* bewiesen

*NERVA:* Schränkt die Geltung der Parallelisierung auf unabhängig verarbeitete Ereignisse ein.

**KM-289 · SUF · Ein getrenntes Raster bestimmt eine passende Verzögerung**

> Eine Beobachtung im Bestätigungsfenster identifiziert die passende Verzögerung eindeutig, wenn die Rasterabstände hinreichend groß sind.

*Lean:* `Research.RecruitedLearnedRelay.separated_grid_identifies_arrival` · *Geltung:* Ganzzahlige Zeitstempel, endliches Laufzeitraster und strikt begrenztes Bestätigungsfenster. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G7 Rekombination · *Hängt ab von:* KM-268 · *Status:* bewiesen

*NERVA:* Verbindet lokale Beobachtungen mit dem Erwerb genau einer Laufzeit für den Kontexthinweis.

**KM-290 · LAW · Ein vorzeitiger Nutzreiz bestätigt keinen Querpfad**

> Liegt die Beobachtung zu früh und sind die Rasterzeiten ausreichend getrennt, bestätigt sie keinen Laufzeitkandidaten.

*Lean:* `Research.RecruitedLearnedRelay.earlier_payload_cannot_form_cross_route` · *Geltung:* Früher sekundärer Nutzreiz vor der passenden virtuellen Ankunft. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G7 Rekombination · *Hängt ab von:* KM-289 · *Status:* bewiesen

*NERVA:* Erklärt die getrennte Bindung der beiden Relais anhand der Reihenfolge der Nutzspikes.

**KM-291 · NEC · Ein gerade vorhandener Nutzreiz ist kein früherer Hinweis**

> Liegt die mögliche Laufzeit über dem verstrichenen Abstand, landet der Kandidat nicht vor der beobachteten Afferenz.

*Lean:* `Research.RecruitedLearnedRelay.recent_payload_cannot_supply_long_route` · *Geltung:* Kandidat aus dem aktuellen Nutzreiz außerhalb der kausalen Bestätigungsspanne. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-289 · *Status:* bewiesen

*NERVA:* Schließt die aktuellen Nutzsensoren als lange Präfixafferenzen im Prüfprotokoll aus.

**KM-292 · LAW · Ein gemeinsames Zeitfenster kann zwei Relais bestätigen**

> Liegen zwei Beobachtungen strikt im passenden Fenster, kann dieselbe Laufzeit an beiden Relais bestätigt werden.

*Lean:* `Research.RecruitedLearnedRelay.shared_window_can_confirm_two_relays` · *Geltung:* Zwei lokale Bestätigungsstellen und ein gemeinsamer früherer Quellspike. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-289 · *Status:* bewiesen

*NERVA:* Erklärt, wie bei laufender Formation ein Querpfad für einen kombinierten Abruf entsteht.

**KM-293 · SUF · Zwei Bestätigungen können die Relaisschwelle erreichen**

> Ausgehend von null ist ein einzelner Anstieg unterschwellig und zwei Anstiege überschreiten die Schwelle oder erreichen sie, wenn die Kappung mindestens an der Schwelle liegt.

*Lean:* `Research.RecruitedLearnedRelay.two_confirmations_can_cross_threshold` · *Geltung:* Zwei aufeinanderfolgende Gewichtserhöhungen einer zuvor stillen Leitung ohne Abnahme. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G7 Rekombination · *Hängt ab von:* KM-289 · *Status:* bewiesen

*NERVA:* Trennt die erste strukturelle Anlage von der späteren Fähigkeit, selbst einen Relaisspike auszulösen.

**KM-294 · SUF · Das Versuchsraster trennt passendes und verschobenes Timing**

> Jeder der vier Versuchsabstände führt genau zur passenden Laufzeit. Früher Nutzspike und verschobenes Raster lassen die Kandidatenmenge leer.

*Lean:* `Research.RecruitedLearnedRelay.protocol_grid_and_controls` · *Geltung:* Vier Laufzeiten sowie zwei zeitliche Negativkontrollen aus LR-0044. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G7 Rekombination · *Hängt ab von:* KM-289, KM-290 · *Status:* bewiesen

*NERVA:* Bindet die nativen Kontrollbedingungen an die strikte lokale Bestätigungsregel.

**KM-295 · LAW · Ein leeres Beobachtungsfenster verändert die Bindung nicht**

> Ohne bestätigende Zielbeobachtung bleiben die Bindung und die bisherige lokale Wechselspur erhalten.

*Lean:* `Research.RecruitedExclusiveRelay.silence_preserves_binding` · *Geltung:* Abstrakter Zustand eines Quell-Laufzeit-Paars. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-278 · *Status:* bewiesen

*NERVA:* Trennt reine Stille von aktiver Wechselbestätigung.

**KM-296 · LAW · Konkurrierende Zielbeobachtungen setzen die Wechselspur zurück**

> Bei mindestens zwei unterschiedlichen Kandidaten bleibt die Bindung erhalten und offene Evidenz wird gelöscht.

*Lean:* `Research.RecruitedExclusiveRelay.competing_targets_cancel_challenge` · *Geltung:* Ein abgeschlossenes Fenster und ein lokaler Quell-Laufzeit-Zustand. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-292 · *Status:* bewiesen

*NERVA:* Verhindert eine Reihenfolgeentscheidung zwischen zwei im Fenster bestätigten Relais.

**KM-297 · LAW · Die beobachtete alte Bindung hat Bestand**

> Sobald das bisherige Ziel im abgeschlossenen Fenster erscheint, bleibt die Bindung erhalten und offene Umleitungsevidenz wird gelöscht.

*Lean:* `Research.RecruitedExclusiveRelay.incumbent_observation_preserves_binding` · *Geltung:* Eine bindende Leitung im reduzierten Modell mit möglichen weiteren Zielbeobachtungen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-279, KM-296 · *Status:* bewiesen

*NERVA:* Schützt den bestehenden Präfixpfad beim erneut präsentierten kombinierten Nutzreiz.

**KM-298 · LAW · Ganzzahlige Zeitstempel bestimmen den genauen Fensterrand**

> Das offene Bestätigungsintervall entspricht auf der ganzzahligen Zeitachse den inklusiven Grenzen von Ankunft plus eins bis zum Fensterrand minus eins.

*Lean:* `Research.RecruitedExclusiveRelay.confirmation_boundary` · *Geltung:* Ganzzahlige Zeitstempel und strikte Bestätigung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G7 Rekombination · *Hängt ab von:* KM-289 · *Status:* bewiesen

*NERVA:* Bestimmt den Zeitpunkt, an dem alle zulässigen Zielbeobachtungen vorliegen.

**KM-299 · LAW · Ein bekräftigtes Ziel setzt die Bestätigung nach einem Ausreißer zurück**

> Nach einem Ausreißer und einer erneuten Beobachtung des alten Ziels benötigt die Alternative wieder drei eindeutige Beobachtungen.

*Lean:* `Research.RecruitedExclusiveRelay.a_reaffirmed_incumbent_blocks_early_rebinding` · *Geltung:* Zwei Relais und eine Bestätigungsschwelle von drei. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-297 · *Status:* bewiesen

*NERVA:* Erfasst den Unterschied zwischen einem einzelnen Ausreißer und einer anhaltenden Umlenkung.

**KM-300 · SUF · Dieselbe Regel ermöglicht Umleitung und Rückwechsel**

> Drei eindeutige alternative Fenster ändern das Ziel und drei spätere Fenster für das erste Ziel stellen dessen Bindung wieder her.

*Lean:* `Research.RecruitedExclusiveRelay.three_unambiguous_windows_allow_round_trip` · *Geltung:* Zwei Relais, ein Quell-Laufzeit-Paar und eindeutig bestätigende Fenster. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-299 · *Status:* bewiesen

*NERVA:* Prüft die Anpassbarkeit der Zeitbindung ohne ein dauerhaft festgeschriebenes Ziel.

**KM-301 · LAW · Die gemeinsame Zulassung erhält das Kontaktbudget**

> Bei gültigem Anfangsbestand ist die verbleibende Kapazität nach Abzug der Abgänge genau die Obergrenze für neue Quellen.

*Lean:* `Research.RecruitedRelayExchange.fits_iff_capacity` · *Geltung:* Ein Ziel und eine Laufzeit im Zählmodell. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-300 · *Status:* bewiesen

*NERVA:* Prüft die Kapazitätsbedingung während eines gebündelten Routentauschs.

**KM-302 · NEC · Ein volles Ziel braucht eine Freigabe je neuer Quelle**

> Wenn der Platz vollständig belegt ist, darf die Zahl der Zugänge die Zahl der tatsächlich freigegebenen Plätze nicht überschreiten.

*Lean:* `Research.RecruitedRelayExchange.saturated_requires_departure` · *Geltung:* Ein belegter Ziel-Laufzeit-Platz mit gültiger Zahl an Abgängen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-301 · *Status:* bewiesen

*NERVA:* Erfasst die Abhängigkeit eines Wechsels von den benachbarten Abgängen.

**KM-303 · LAW · Eine ausgeglichene Umbuchung bewahrt die Belegung**

> Wenn jedes Ziel ebenso viele Zugänge wie Abgänge hat, hat es danach genau so viele Quellen wie zuvor.

*Lean:* `Research.RecruitedRelayExchange.balanced_exchange_preserves_occupancy` · *Geltung:* Beliebige Menge von Ziel-Laufzeit-Plätzen und tatsächliche Abgänge. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-301 · *Status:* bewiesen

*NERVA:* Begründet den Erhalt der Belegung für geschlossene Tauschzyklen.

**KM-304 · SUF · Zwei volle Relais können bestätigte Quellen tauschen**

> Bei Budget eins sind für das Paar entweder keine Änderung oder zwei wechselseitige Änderungen zulässig.

*Lean:* `Research.RecruitedRelayExchange.full_pair_requires_both_moves` · *Geltung:* Zwei voll belegte Relaisplätze bei gemeinsamer Laufzeit. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-302, KM-303 · *Status:* bewiesen

*NERVA:* Verbindet zwei getrennte bestätigte Beobachtungsfolgen mit einem gemeinsamen Umbau.

**KM-305 · NEC · Ein blockiertes Kettenende verhindert vorgelagerte Ankünfte**

> Eine bestätigte Route kann an einem belegten Kettenende ohne Abgang keinen Platz freimachen. Damit ist auch die Ankunft an ihrem Ursprung blockiert.

*Lean:* `Research.RecruitedRelayExchange.blocked_tail_propagates` · *Geltung:* Zwei aufeinanderfolgende Reservierungen mit Platzbudget eins. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-302 · *Status:* bewiesen

*NERVA:* Erfasst, warum ein abgelehnter Wechsel auch seine zugesagte Freigabe zurückzieht.

**KM-306 · NEC · Ein voller Relaisnachfolger muss beim Zugriff freigeben**

> Wenn der Vorgänger seinen Kontakt im Ziel beantragt und die Umbuchung zulässig ist, muss der Nachfolger seinen bisherigen Kontakt abgeben.

*Lean:* `Research.RecruitedRelayCycle.follow` · *Geltung:* Ein voll belegter Relaisplatz mit Kapazität eins in einer Zielpermutation. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-302 · *Status:* bewiesen

*NERVA:* Erfasst die Abhängigkeit zwischen zwei aufeinanderfolgenden Relaiswechseln.

**KM-307 · NEC · Die Freigabepflicht setzt sich entlang der Umlaufbahn fort**

> Von einem beantragten Abgang aus sind bei zulässiger Umbuchung alle endlich vielen Nachfolger auf dem Weg ebenfalls als Abgänge gesetzt.

*Lean:* `Research.RecruitedRelayCycle.follow_iterate` · *Geltung:* Beliebige Iteration einer Relaispermutation, Kapazität eins. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-306 · *Status:* bewiesen

*NERVA:* Erklärt die Kopplung über mehr als zwei Relaisplätze.

**KM-308 · LAW · Ein voller Einzelzyklus lässt nur einen vollständigen oder leeren Tausch zu**

> Erreicht jeder Platz jeden anderen durch Iteration der Permutation, ist die Kapazitätsbedingung genau dann erfüllt, wenn alle oder keine vorgesehenen Abgänge gewählt sind.

*Lean:* `Research.RecruitedRelayCycle.full_cycle_all_or_none` · *Geltung:* Ein zusammenhängender Permutationszyklus voll belegter Plätze mit Kapazität eins. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-303, KM-307 · *Status:* bewiesen

*NERVA:* Verallgemeinert die Kapazitätsaussage über den paarweisen Tausch hinaus.

**KM-309 · IMP · Eine fehlende Freigabe blockiert den unvollständigen Zyklus**

> Bei mindestens einer angeforderten und einer ausbleibenden Freigabe ist die Teilumbuchung eines vollen Zyklus unmöglich.

*Lean:* `Research.RecruitedRelayCycle.missing_release_blocks_cycle` · *Geltung:* Eine einzige volle Umlaufbahn und mindestens ein bestätigter Kandidat. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-308 · *Status:* bewiesen

*NERVA:* Formuliert die Kapazitätserwartung für den Kontrollarm mit fehlender dritter Bestätigung.

**KM-310 · LAW · Kontaktbuchungen disjunkter Domänen kommutieren**

> Zwei Buchungen, die jeweils nur ihre eigenen Zielplätze ändern, erzeugen in beiden Reihenfolgen dieselbe Belegung.

*Lean:* `Research.RecruitedRelayCycle.independent_domain_updates_commute` · *Geltung:* Disjunkte Zielzuordnung und gegebene Änderungen der Belegungszahlen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-301 · *Status:* bewiesen

*NERVA:* Erfasst im Zählmodell die Unabhängigkeit der Buchung nach Kandidatendomänen.

**KM-311 · LAW · Zwei unterschwellige Eingänge lösen gemeinsam den lokalen Marker aus**

> Liegt die Summe zweier Beiträge über der Schwelle oder genau darauf, während jeder einzeln unterschwellig bleibt, benötigt der Marker beide Ankünfte.

*Lean:* `Research.RecruitedRelayFeedback.marker_iff_coincidence` · *Geltung:* Summation zweier Beiträge am selben Zeitpunkt bei positiver Schwelle. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-298 · *Status:* bewiesen

*NERVA:* Prüft die getrennte Notwendigkeit des Nachbarspikes und des lokalen Takts.

**KM-312 · SUF · Die nachgeschaltete Marker-Afferenz kann den Kandidaten bestätigen**

> Liegt die Summe aus Markerversatz und Beobachtungslaufzeit strikt zwischen null und Fensterbreite, fällt die Beobachtung in das gültige Bestätigungsfenster.

*Lean:* `Research.RecruitedRelayFeedback.marker_arrival_confirmed` · *Geltung:* Ganzzahlige Zeitstempel im lokalen Kandidatenfenster. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-298, KM-311 · *Status:* bewiesen

*NERVA:* Bindet den nativen Markerzeitpunkt an die anschließende Laufzeit der Beobachtungsafferenz.

**KM-313 · NEC · Eine zu späte Beobachtung liefert in diesem Fenster keine Evidenz**

> Ab dem Fensterrand fällt die nachgeschaltete Beobachtung außerhalb des offenen Bestätigungsintervalls.

*Lean:* `Research.RecruitedRelayFeedback.delayed_observation_beyond_window` · *Geltung:* Ganzzahlige Zeitstempel mit striktem Fensterschluss. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-298, KM-312 · *Status:* bewiesen

*NERVA:* Bestimmt die zeitliche Grenze der lokalen Rückkopplungswirkung.

**KM-314 · LAW · Die gleiche Eingabe kann nach dem Lernen einen anderen Nachbarvorschlag auslösen**

> Wenn bei gleicher Eingabe zwei Senderzustände verschiedene Relais ausgeben, unterscheiden sich die von ihnen bestätigten Zielvorschläge auch beim Empfänger.

*Lean:* `Research.RecruitedRelayFeedback.sender_change_changes_proposal` · *Geltung:* Bindungsprojektion einer vollständig bestätigten und kapazitätsgültigen Permutation. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-308, KM-311 · *Status:* bewiesen

*NERVA:* Trennt die feste externe Präfixfolge vom beobachteten gelernten Zustand des Nachbarn.

**KM-315 · SUF · Die Richtung der Unterbrechung trennt beide Lernphasen**

> Bei beiden intakten Richtungen rotiert jede Domäne. Eine Unterbrechung des Hinwegs lässt beide Zuordnungen bestehen, eine Unterbrechung des Rückwegs lässt nur die zweite Domäne rotieren.

*Lean:* `Research.RecruitedRelayFeedback.paired_ablation_separates_directions` · *Geltung:* Zwei nacheinander bestätigte Permutationen bei gemeinsamem Anfangszustand und fester Präfixfolge. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-308, KM-314 · *Status:* bewiesen

*NERVA:* Erfasst die Vorhersage für beide gerichteten Unterbrechungen des nativen Versuchs.

**KM-316 · LAW · Die Präfixspur und der Nachbarspike bleiben einzeln unterschwellig**

> Die abfallende Präfixspur und der Nachbarbeitrag sind für jedes nichtnegative Spuralter jeweils kleiner als die Schwelle eins.

*Lean:* `Research.RecruitedPrefixFeedback.individual_contributions_below_threshold` · *Geltung:* Exponentielle Spur mit Zeitkonstante 20 ms, Präfixgewicht 0,65 und Nachbargewicht 0,60. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-311 · *Status:* bewiesen

*NERVA:* Zeigt, dass ein getrenntes Signal an einem ruhenden Marker keine Aktivierung verursacht.

**KM-317 · SUF · Die verbleibende Präfixspur genügt zusammen mit dem Nachbarspike**

> Bis zu einem Spuralter von 6.945 µs erreicht die Summe aus Präfixspur und Nachbarbeitrag die Schwelle eins.

*Lean:* `Research.RecruitedPrefixFeedback.trace_and_feedback_reach_threshold` · *Geltung:* Ein Präfiximpuls, ein Nachbarimpuls und der Zeitbereich des nativen Versuchs. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-311, KM-316 · *Status:* bewiesen

*NERVA:* Erfasst auch die Markeremission in der verspäteten Kontrolle.

**KM-318 · LAW · Gleiche Leitungszeiten heben sich beim relativen Beobachtungszeitpunkt auf**

> Bei gleicher Laufzeit der beiden Wege hängt die relative Beobachtungszeit vom Abstand der Rohpräfixe und von den lokalen Weiterleitungen ab.

*Lean:* `Research.RecruitedPrefixFeedback.common_delay_cancels` · *Geltung:* Zwei gleich lange Präfixwege und ganzzahlige Zeitstempel. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-312 · *Status:* bewiesen

*NERVA:* Erlaubt dieselbe Präfixdifferenz für die vier im Versuch gelernten Laufzeiten.

**KM-319 · SUF · Der geprüfte zeitliche Versatz bleibt innerhalb des Bestätigungsfensters**

> Bei nominalem Beobachtungsversatz von 70 µs und Abweichung bis 25 µs bleibt die Beobachtung strikt nach Ankunft und vor Fensterschluss bei 150 µs.

*Lean:* `Research.RecruitedPrefixFeedback.jitter_grid_confirmed` · *Geltung:* Ganzzahlige Zeitstempel und die geprüften Zeitabstände. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-312, KM-318 · *Status:* bewiesen

*NERVA:* Begründet, warum die drei verschiedenen Rohpräfixabstände Evidenz für dieselbe Bindung liefern.

**KM-320 · IMP · Die verspätete Beobachtung trifft auch keinen anderen Rasterpunkt**

> Der zusätzliche Brückenversatz von 200 µs hebt die Bestätigung der gelernten Laufzeit auf und erreicht beim geprüften Abstand keinen anderen Kandidaten.

*Lean:* `Research.RecruitedPrefixFeedback.delayed_bridge_misses_delay_grid` · *Geltung:* Striktes 150-µs-Fenster, Versatz bis 25 µs und Mindestabstand der Laufzeiten von 1.300 µs. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-313, KM-317, KM-319 · *Status:* bewiesen

*NERVA:* Trennt die Markeremission von der eigentlichen Lernbestätigung.

**KM-321 · LAW · Ein stummes Fenster kann das Gewicht weiter senken**

> Ohne beobachtetes Ziel führt der vollendete Gewichtsschritt unabhängig vom Konfliktschutz zur üblichen begrenzten Abwertung.

*Lean:* `Research.RecruitedAmbiguousFeedback.silence_still_depresses` · *Geltung:* Gewicht eines Altpfads und ein stummes Beobachtungsfenster. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-295, KM-313 · *Status:* bewiesen

*NERVA:* Begrenzt den Schutz auf Konflikte mit vorhandener alternativer Evidenz.

**KM-322 · LAW · Die direkt bestätigte Altverbindung behält die Potenzierung**

> Wenn das bisherige Ziel beobachtet wird, erzeugt der vollendete Schritt seinen normalen begrenzten Zuwachs, auch bei zusätzlichen Beobachtungen.

*Lean:* `Research.RecruitedAmbiguousFeedback.direct_confirmation_still_potentiates` · *Geltung:* Gewicht eines exklusiven Altpfads mit rechtzeitiger eigener Beobachtung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-297 · *Status:* bewiesen

*NERVA:* Trennt den neutralen Konfliktschutz von direkter Nutzungsbestätigung.

**KM-323 · LAW · Die alte Regel senkt das Gewicht auch bei Streit zwischen Alternativen**

> Ohne eigene Bestätigung und ohne Schutz ist das neue Gewicht bei positivem Gewicht und positivem Abwertungsschritt streng kleiner.

*Lean:* `Research.RecruitedAmbiguousFeedback.legacy_loses_weight_without_incumbent` · *Geltung:* Ein Gewichtsschritt mit positiver Abwertung und gegebenen lokalen Beobachtungen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-296, KM-321 · *Status:* bewiesen

*NERVA:* Erklärt, warum der Erhalt der Kontakt-ID im Kontrollarm den Abruf nicht erhält.

**KM-324 · LAW · Eine Folge widersprüchlicher Fenster lässt das geschützte Gewicht konstant**

> Wenn in jedem Fenster mindestens zwei unterschiedliche Alternativen und kein Altziel beobachtet werden, erhält der Schutz das Gewicht nach jeder endlichen Fensterfolge exakt.

*Lean:* `Research.RecruitedAmbiguousFeedback.repeated_ambiguity_preserves_weight` · *Geltung:* Abgeschlossene, dem Altpfad zugeordnete Gewichtsschritte ohne andere Gewichtseingriffe. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-296, KM-321, KM-322 · *Status:* bewiesen

*NERVA:* Gibt die lokale Erhaltungsbedingung für die widersprüchlichen nativen Rückmeldungen an.

**KM-325 · SUF · Nach einem Konflikt benötigt die Alternative wieder drei Fenster**

> Zwei bereits gesammelte Stimmen werden durch zwei verschiedene Alternativen verworfen. Die ersten zwei nachfolgenden eindeutigen Fenster lassen die Bindung bestehen, das dritte lässt wechseln.

*Lean:* `Research.RecruitedAmbiguousFeedback.conflict_requires_fresh_unambiguous_windows` · *Geltung:* Drei Zielplätze und Bestätigungsschwelle drei, abstrahiert vom Platzbudget. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-296, KM-300 · *Status:* bewiesen

*NERVA:* Verknüpft den erhaltenen Abruf mit der weiter bestehenden Fähigkeit zur erneuten Anpassung.

**KM-326 · LAW · Eine volle Zweierbelegung braucht einen Abgang für jeden Zugang**

> Bei zwei belegten Kontakten lässt die Kapazitätsregel eine Eingangsgruppe genau dann zu, wenn mindestens so viele Kontakte tatsächlich abgehen.

*Lean:* `Research.RecruitedSharedSlotCycle.full_slot_fits_iff` · *Geltung:* Ein Ziel, eine Laufzeit und eine Kapazität von zwei Kontakten. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-301, KM-302 · *Status:* bewiesen

*NERVA:* Spezialisiert die lokale Freigabebilanz auf den verwendeten Vier-Relais-Versuch.

**KM-327 · LAW · Überlappende Zyklen haben genau drei kapazitätsgültige Teilmengen**

> Zwei dreiteilige Zyklen mit gemeinsamem Abgang erlauben jeweils einen vollständigen Zyklus oder die leere Änderung. Ihre Vereinigung würde den gemeinsamen Eingangsplatz überbuchen.

*Lean:* `Research.RecruitedSharedSlotCycle.feasible_batches` · *Geltung:* Vier volle Plätze und die fünf vorgesehenen Umleitungen des Versuchs. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-308, KM-326 · *Status:* bewiesen

*NERVA:* Trennt die Kapazitätsfrage von der Auswahl einer gültigen Teilmenge.

**KM-328 · LAW · Die konservative Streichung lässt bei beiden Bestätigungen alles warten**

> Wenn beide Rückwege dieselbe Freigabe beanspruchen, streicht die Regel beide und anschließend die Umleitungen, die auf deren Freigaben angewiesen sind.

*Lean:* `Research.RecruitedSharedSlotCycle.overlapping_cycles_block_without_priority` · *Geltung:* Rundenweise Streichung im konkreten Modell der beiden überlappenden Zyklen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-305, KM-327 · *Status:* bewiesen

*NERVA:* Erfasst den dokumentierten Fall ohne Priorität zwischen gültigen Teilzyklen.

**KM-329 · NEC · Ohne den gemeinsamen Abgang kann keiner der vorbereiteten Äste wechseln**

> Vor Bestätigung der gemeinsamen Leitung gibt es am vollen Ziel keinen freien Kontakt für einen Rückweg. Die vorbereiteten Äste finden dadurch keine vollständige Umbuchung.

*Lean:* `Research.RecruitedSharedSlotCycle.no_cycle_without_shared_release` · *Geltung:* Beide vorbereiteten Äste vor der Bestätigung der gemeinsamen Abfahrt. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-306, KM-326 · *Status:* bewiesen

*NERVA:* Erklärt den Topologieerhalt in der ersten Hälfte der nativen Beobachtungen.

**KM-330 · SUF · Ein widerrufener Rückweg macht den jeweils anderen Zyklus ausführbar**

> Nach Widerruf eines Rückwegs bleibt der andere Zyklus vollständig kapazitätsgültig. Der vorgelagerte Teil des widerrufenen Astes wird in derselben Entscheidung verworfen.

*Lean:* `Research.RecruitedSharedSlotCycle.one_revocation_unblocks_the_other` · *Geltung:* Vier volle Ziele mit gemeinsamem Abgang und einer zurückgenommenen Rückverbindung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-327, KM-328 · *Status:* bewiesen

*NERVA:* Formuliert den erwarteten nativen Wechsel beider symmetrischer Widerrufsarme.

**KM-331 · LAW · Gleiche Evidenz hält zwei konkurrierende Rückwege offen**

> Bei geschlossenem Fenster und gleichem Bestätigungsstand erhält keiner der beiden Rückwege die einzelne Freigabe.

*Lean:* `Research.RecruitedRankedSlotCycle.equal_evidence_waits` · *Geltung:* Zwei qualifizierte Rückwege, ein gemeinsamer Platz. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-327 · *Status:* bewiesen

*NERVA:* Definiert den Gleichstandsarm des nativen Versuchs.

**KM-332 · LAW · Ein laufendes Folgefenster vertagt die Entscheidung**

> Ein noch offenes Folgefenster an einem schon qualifizierten Rückweg hält den gemeinsamen Zielplatz unabhängig von den bisherigen Bestätigungszahlen.

*Lean:* `Research.RecruitedRankedSlotCycle.open_window_waits` · *Geltung:* Zwei qualifizierte Rückwege mit mindestens einem laufenden Folgefenster. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-331 · *Status:* bewiesen

*NERVA:* Formuliert den Aufschub bei zeitlich versetzten Fensterabschlüssen.

**KM-333 · LAW · Strikt mehr lokale Bestätigungen entscheiden bei geschlossenen Fenstern**

> Die einzelne Freigabe wird genau dann für einen Rückweg eingeplant, wenn sein Bestätigungsstand strikt über dem des anderen liegt.

*Lean:* `Research.RecruitedRankedSlotCycle.strict_evidence_chooses` · *Geltung:* Zwei qualifizierte Rückwege mit geschlossenen Fenstern. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-331, KM-332 · *Status:* bewiesen

*NERVA:* Legt beide Auswahlrichtungen ohne Priorität durch Kontakt-ID fest.

**KM-334 · SUF · Die gewählte Seite kann den vollständigen Zyklus schließen**

> Bei bestehendem gemeinsamen Abgang bleibt nach der Kapazitätsprüfung der gewählte Dreierzyklus oder bei Aufschub die leere Änderung. Alle Ergebnisse erfüllen die Platzgrenzen.

*Lean:* `Research.RecruitedRankedSlotCycle.settled_batches` · *Geltung:* Vier volle Plätze und die vorbereiteten Äste des Versuchs. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-327, KM-328, KM-333 · *Status:* bewiesen

*NERVA:* Legt die exakten kapazitätsgültigen Zielzuordnungen für die Rust-Prüfung fest.

**KM-335 · NEC · Evidenz ersetzt keine tatsächliche Freigabe**

> Ohne gemeinsamen Abgang wird jeder eingeplante Rückweg bei der Kapazitätsprüfung gestrichen. Die Entscheidung bleibt leer.

*Lean:* `Research.RecruitedRankedSlotCycle.rank_cannot_replace_release` · *Geltung:* Vier volle Plätze ohne den gemeinsam benötigten Abgang. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-329, KM-334 · *Status:* bewiesen

*NERVA:* Begrenzt die Wirkung selbst stark bestätigter Umleitungen.

**KM-336 · LAW · Die Schlägerbewegung respektiert die Feldgrenzen**

> Die begrenzte Schlägermitte liegt nach jeder horizontalen Aktion im zulässigen Intervall.

*Lean:* `Research.PaddleBall.paddle_step_bounds` · *Geltung:* Ganzzahlige Schlägermitte und geordnete Feldgrenzen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Spezifiziert den Motorport der Welt unabhängig vom neuronalen Ausgang.

**KM-337 · LAW · Ein gespiegelter Übertritt bleibt im Spielfeld**

> Die Spiegelung eines Schritts, der höchstens eine Feldbreite über einen Rand reicht, landet im zulässigen Intervall.

*Lean:* `Research.PaddleBall.reflection_bounds` · *Geltung:* Ganzzahlige Position eines Balls nach einem Subschritt. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Spezifiziert die Gegenwirkung des sichtbaren Feldrands.

**KM-338 · LAW · Eine Rechtsaktion gewinnt Treffer genau im rechts hinzugekommenen Intervall**

> Ein Ball wird erst nach Bewegung nach rechts abgefangen, wenn er im neuen Abdeckungsintervall und rechts der alten Kante liegt.

*Lean:* `Research.PaddleBall.right_step_gains_iff` · *Geltung:* Ein Kontakt derselben Ballbahn und eine effektive horizontale Aktion. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-336 · *Status:* bewiesen

*NERVA:* Formuliert den kausalen Vergleich einer ausgeführten Rechtsaktion mit Stillhalten.

**KM-339 · LAW · Eine Linksaktion gewinnt Treffer genau im links hinzugekommenen Intervall**

> Ein Ball wird erst nach Bewegung nach links abgefangen, wenn er im neuen Abdeckungsintervall und links der alten Kante liegt.

*Lean:* `Research.PaddleBall.left_step_gains_iff` · *Geltung:* Ein Kontakt derselben Ballbahn und eine effektive horizontale Aktion. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-336 · *Status:* bewiesen

*NERVA:* Formuliert den gespiegelten kausalen Vergleich einer ausgeführten Linksaktion.

**KM-340 · SUF · Die langsamste Angabe erreicht die Schlägerebene innerhalb des Zeitbudgets**

> Von der höchsten zulässigen Startposition mit der kleinsten abwärts gerichteten Geschwindigkeit sind höchstens 128 Subschritte bis zur Schlägerebene nötig.

*Lean:* `Research.PaddleBall.first_contact_in_serve` · *Geltung:* Konstante Vertikalbewegung während der ersten Abwärtsbahn der Versuchswelt. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-337 · *Status:* bewiesen

*NERVA:* Begründet den Vergleich einer ersten Gelegenheit pro Angabe trotz abweichender Schlägeraktionen.

**KM-341 · LAW · Drei einzelne Schaltkontraste ergeben den vollständigen Unterschied**

> Die Differenz zwischen vollständig aktiven und eingefrorenen Regeln zerfällt exakt in drei bedingte Einzeleffekte entlang einer Einschaltreihenfolge.

*Lean:* `Research.PaddlePlasticity.joint_change_decomposes` · *Geltung:* Ganzzahlige Messwerte für drei unabhängig schaltbare Regeln. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Stellt den Vergleich aller aktiven Regeln mit einer kontrollierten Folge gepaarter Änderungen in Beziehung.

**KM-342 · SUF · Einheitliche Dämpfung in vier Hintergründen erzwingt einen negativen Mittelwert**

> Wenn der Effekt in jedem der vier Hintergründe strikt negativ ist, ist auch ihr gleich gewichteter Mittelwert negativ.

*Lean:* `Research.PaddlePlasticity.consistent_suppression` · *Geltung:* Ein Mechanismus mit zwei weiteren unabhängig schaltbaren Regeln. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-341 · *Status:* bewiesen

*NERVA:* Erfasst die stärkere Aussage, dass ein Motoraktivitätseffekt bei denselben Seeds über mehrere Hintergründe erhalten bleibt.

**KM-343 · IMP · Ein negativer Mittelwert lässt positive bedingte Effekte zu**

> Selbst bei nichtnegativen Pulszahlen kann ein Mechanismus im Mittel dämpfen und unter einer der vier Bedingungen mehr Pulse auslösen.

*Lean:* `Research.PaddlePlasticity.negative_average_allows_increase` · *Geltung:* Ein ganzzahliges Gegenbeispiel mit vier Hintergrundbedingungen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-342 · *Status:* bewiesen

*NERVA:* Begrenzt die Schlussfolgerung aus zusammengefassten Ablationseffekten.

**KM-344 · LAW · Der erste Kontakt fällt ins sechste Bildintervall**

> Die Abwärtsbahnen mit den verwendeten Subpixelstarts erreichen die Schlägerebene nach dem vierzigsten und spätestens beim achtundvierzigsten Subschritt.

*Lean:* `Research.PaddleForecast.contact_in_sixth_frame` · *Geltung:* Zwischen 32 und 56 Subpixeln Startversatz ab der gemeinsamen Ansicht und konstante vertikale Schrittweite acht. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-340 · *Status:* bewiesen

*NERVA:* Sichert den verbleibenden Bewegungshorizont in der gepaarten Ballaufgabe.

**KM-345 · LAW · Die beiden ersten Kontaktintervalle liegen auf getrennten Seiten**

> Unter den geprüften Startbedingungen liegt der linke Kontakt bei höchstens vier Pixeln und der rechte bei mindestens zehn Pixeln.

*Lean:* `Research.PaddleForecast.separated_contacts` · *Geltung:* Mittlere Bildspuren sechs und acht mit gespiegelten seitlichen Feldgrenzen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-337, KM-344 · *Status:* bewiesen

*NERVA:* Verknüpft die Richtung im Bildverlauf mit unterschiedlichen Aufgaben für den Schläger.

**KM-346 · IMP · Das gemeinsame Bild legt keine Schlägerstellung für beide Kontakte fest**

> Die Flugrichtungen teilen die aktuelle beobachtbare Mitte und dieselbe Schlägerposition. Keine einzelne Schlägerstellung deckt beide möglichen ersten Kontaktpunkte ab.

*Lean:* `Research.PaddleForecast.current_view_ambiguous` · *Geltung:* Die zwei Richtungen pro getesteter Bildspur bei unveränderter Abdeckungsbreite. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-345 · *Status:* bewiesen

*NERVA:* Motiviert die kausale Abfrage mit gleicher aktueller Ansicht und anderer zeitlicher Vorgeschichte.

**KM-347 · LAW · Fünf A/D-Schritte erreichen die beiden Abfangstellungen**

> Von der Schlägermitte sieben führen fünf gleichgerichtete Schritte bei geklemmten Feldgrenzen zu zwei beziehungsweise zwölf.

*Lean:* `Research.PaddleForecast.five_moves_reach_centers` · *Geltung:* Der feste A/D-Prüfcontroller mit Schlägergrenzen zwei und dreizehn. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-336 · *Status:* bewiesen

*NERVA:* Stellt die konkrete Aktion des Prüfcontrollers formal dar.

**KM-348 · SUF · Die rechtzeitig erreichten Stellungen fangen die zugehörigen Bälle**

> Die Zielmitte zwei deckt den linken und die Zielmitte zwölf den rechten Kontakt im geprüften Bereich ab.

*Lean:* `Research.PaddleForecast.five_moves_cover` · *Geltung:* Erster Kontakt für die beiden mittleren Bildspuren und den geprüften Subpixelbereich. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-345, KM-347 · *Status:* bewiesen

*NERVA:* Trennt die Machbarkeit des Eingriffs von der gelernten Bestimmung seiner Richtung.

**KM-349 · LAW · Der geprüfte Bildversatz erhält zeitlichen Vorlauf und Bestätigung**

> Ein Versatz der älteren Ansicht um höchstens 55 Mikrosekunden lässt die verzögerte Ankunft vor dem nächsten Bild und innerhalb des verwendeten Bestätigungsfensters.

*Lean:* `Research.PaddleForecast.jitter_keeps_arrival_early` · *Geltung:* Die festen Leitungszeiten und der begrenzte zeitliche Versatz des Versuchs. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Spezifiziert das Zeitfenster für den nativen Frühspike bei zeitlich variierter Probe.

**KM-350 · SUF · Die beobachtete Wirkung bestimmt den passenden Motorport**

> Im bijektiven Zweikanalfall reicht die beobachtete Wirkung eines Ports, um für jede gewünschte Richtung einen wirksamen Port zu bestimmen.

*Lean:* `Research.PaddleMotor.observed_effect_is_sufficient` · *Geltung:* Zwei Ports, zwei Richtungen und eine feste normale oder vertauschte Belegung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die inverse Zuordnung aus natürlichen Aktionsfolgen.

**KM-351 · LAW · Das Gegenlayout kehrt die Wirkung eines gelernten Ports um**

> Eine für die bisherige Belegung richtige Aktion bewegt den Schläger nach Vertauschung in die Gegenrichtung.

*Lean:* `Research.PaddleMotor.crossed_layout_moves_opposite` · *Geltung:* Ein unveränderter Motorpuls und eine vertauschte symmetrische Schlägersteuerung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-350 · *Status:* bewiesen

*NERVA:* Spezifiziert den gepaarten Eingriff bei derselben nativen Motorspur.

**KM-352 · LAW · Zeitgerechte Wirkung bestätigt die lokale Aktionskopie**

> Die normale Ankunft liegt im Bestätigungsfenster. Eine um 1.200 Mikrosekunden versetzte Bildfolge erreicht es zu spät.

*Lean:* `Research.PaddleMotor.timed_effect_confirms` · *Geltung:* Die festen Leitungszeiten und der Kontrollversatz der beiden Praxisbilder. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-349 · *Status:* bewiesen

*NERVA:* Trennt die sichtbare Bewegung von ihrer zeitgerechten Verbindung mit dem ausgeführten Port.

**KM-353 · LAW · Unbestätigte Ankünfte summieren sich zur gekappten Depression**

> Wiederholt gekappte Verringerung ohne Bestätigung entspricht in der diskreten Abstraktion der einmaligen Abziehung des Gesamtbetrags.

*Lean:* `Research.PaddleMotor.residual_after_misses` · *Geltung:* Ganzzahliges nichtnegatives Gewicht und konstanter Depressionsschritt. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beschreibt die Abnahme früher brauchbarer Afferenzen nach Ausbleiben ihrer Bestätigung.

**KM-354 · SUF · Sechzehn unbestätigte Ankünfte können einen alten Pfad abbauen**

> Bei Skalierung auf Gewicht 200 und Depressionsschritt 18 fällt der alte Kandidat nach 16 unbestätigten Ankünften auf null.

*Lean:* `Research.PaddleMotor.old_binding_expires_after_sixteen` · *Geltung:* Diskrete Abstraktion der Gewichte des Umstellungsversuchs. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-353 · *Status:* bewiesen

*NERVA:* Gibt eine hinreichende Schranke für das Verschwinden der alten Zuordnung im Modell.

**KM-355 · LAW · Jeder Motorpuls bleibt bei geprüftem Versatz im zugehörigen Bildfenster**

> Die mechanische Zuordnung der fünf zeitlich getrennten Motorpulse bleibt bei bis zu 55 Mikrosekunden Prüfversatz eindeutig.

*Lean:* `Research.PaddleMotor.burst_pulse_in_its_frame` · *Geltung:* Zeitlicher Teil der Schlägeraktion mit 50 Millisekunden pro Bild. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-349 · *Status:* bewiesen

*NERVA:* Verknüpft nativen Motorzeitpunkt mit der physischen Aktion im korrekten Bildfenster.

**KM-356 · SUF · Die Bildtoleranz deckt die aktuelle Subpixelposition ab**

> Wenn der Bildvergleich Halten ergibt, liegt jede Subpixelposition der aktuellen Ballspalte innerhalb der Fangbreite.

*Lean:* `Research.PaddleTracking.hold_covers_current_pixel` · *Geltung:* Diskrete Rasterspalten mit 64 Subpixeleinheiten und einer Fanghalbbreite von zwei Pixeln. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gibt eine geometrische Bedingung für Halten bei einem senkrechten Aufschlag.

**KM-357 · LAW · Ein ausgeführter Bildbefehl verringert den aktuellen Spaltenabstand**

> Bei sichtbarem Ball und gültiger Schlägerposition verkürzt jeder ausgeführte Befehl außerhalb der Bildtoleranz den aktuellen Spaltenabstand um eins.

*Lean:* `Research.PaddleTracking.motion_reduces_current_error` · *Geltung:* Ein Bewegungsschritt mit Randbegrenzung und mit festgehaltener Ballspalte. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Charakterisiert die unmittelbare geometrische Wirkung vor der nächsten Ballbewegung.

**KM-358 · LAW · Ein Seitenwechsel im Sensorbild kehrt den Bewegungsbefehl um**

> Liegt die sichtbare Ballspalte zuerst links und später rechts jenseits der Toleranz, folgen entgegengesetzte Bewegungsbefehle.

*Lean:* `Research.PaddleTracking.new_view_reverses_drive` · *Geltung:* Zwei Sensorbilder mit beliebigen Schlägerpositionen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbindet aktualisierte Sicht mit dem Richtungswechsel nach einer abweichenden Ballbewegung.

**KM-359 · LAW · Beim Halten ist die Vorhersage höchstens ein Pixel entfernt**

> Wenn der Bildvergleich Halten ergibt, beträgt der Abstand des Schlägerzentrums zum Ziel höchstens eine Spalte.

*Lean:* `Research.PaddleIntercept.hold_distance` · *Geltung:* Ganzzahliger Bildvergleich mit einer Toleranz von einem Pixel. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbindet motorische Ruhe mit der erreichten Zieltoleranz.

**KM-360 · SUF · Ausreichend viele Schritte erreichen das vorhergesagte Ziel**

> Bei einer konstanten Zielspalte reicht eine Schrittzahl ab dem anfänglichen Abstand minus eins, um den Schläger innerhalb der Toleranz auszurichten.

*Lean:* `Research.PaddleIntercept.forecast_reachable_in` · *Geltung:* Ganzzahlige Schlägerbewegung pro Bild bei gültigem Schlägerzentrum und konstantem gültigem Ziel. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-357, KM-359 · *Status:* bewiesen

*NERVA:* Gibt den nötigen Vorlauf für die geführte Schlägerbewegung an.

**KM-361 · SUF · Ein genauer und rechtzeitiger Zielspike genügt für den Ballkontakt**

> Bei ausreichendem Vorlauf und einem Fehler von höchstens 64 Subpixeleinheiten liegt der tatsächliche Kontakt innerhalb der Fangbreite.

*Lean:* `Research.PaddleIntercept.catch_with_accurate_forecast` · *Geltung:* Konstante gültige Vorhersage mit begrenztem Fehler und genügend Bewegungsschritten bis zur Kontaktebene. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-360 · *Status:* bewiesen

*NERVA:* Verbindet die Genauigkeit und den Vorlauf einer visuell gelernten Region mit dem physischen Kontakt.

**KM-362 · LAW · Die frühere Motorleitung und die reaktive Sperre liegen im selben Bildfenster**

> Frische Vorhersage und Kurzzeitspur hemmen die reaktive Leitung beim Eintreffen ihres Eingangs. Eine frische Vorhersage hemmt zusätzlich die Kurzzeitspur rechtzeitig.

*Lean:* `Research.PaddleIntercept.predictive_pulse_precedes_reactive` · *Geltung:* Ganzzahlige Zeitkonstanten im Pfad vom visuellen Bereich zum Motor. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeigt die relative Laufzeit der beiden Wege in der Probe mit Vorhersage.

**KM-363 · LAW · Identifizierbarkeit aus einer Beobachtung**

> Ein fehlerfreier Leser existiert genau dann, wenn gleiche Beobachtungen immer dasselbe Ziel erfordern.

*Lean:* `Research.Grounding.identifiable_iff` · *Geltung:* Beliebige deterministische Beobachtung mit mindestens einer möglichen Antwort. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeichen können über Schriftarten hinweg unterscheidbar bleiben. Die Existenz eines Lesers lässt den Lernweg offen.

**KM-364 · LAW · Obergrenze der Treffer bei Reizkollisionen**

> Die Trefferzahl ist höchstens die Summe der häufigsten Zielhäufigkeiten je identischer Eingabe.

*Lean:* `Research.Grounding.hits_le_ceiling` · *Geltung:* Endlich viele indizierte Proben und eine feste Antwort je vollständiger Beobachtung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Macht Informationsverluste der Bildverarbeitung auch bei ungleich häufigen Zielen messbar.

**KM-365 · SUF · Schärfe der Trefferschranke**

> Auf einer nichtleeren Stichprobe erreicht ein freier Leser die Summe der Gruppenmaxima exakt.

*Lean:* `Research.Grounding.ceiling_attained` · *Geltung:* Rückblickende Auswahl mit vollständigen Zielwerten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-364 · *Status:* bewiesen

*NERVA:* Sichert die Rechengrenze ab. Der Leser bleibt von Training und Steuerung getrennt.

**KM-366 · IMP · Verlust durch deterministische Verdichtung**

> Eine weitere deterministische Abbildung der Beobachtungen kann die maximal erreichbare Trefferzahl nicht erhöhen.

*Lean:* `Research.Grounding.projection_bound` · *Geltung:* Feste nichtleere Stichprobe ohne zusätzliche Information. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-364, KM-365 · *Status:* bewiesen

*NERVA:* Erlaubt den Vergleich von Rohpixeln, Sensorwerten und neuronalen Antworten bei gleichen Startbedingungen.

**KM-367 · NEC · Evidenz vor einer abweichenden Tastenfolge**

> Verschiedene korrekt ausgegebene Folgen erfordern einen Unterschied in der Wahrnehmung an einem tatsächlich gemeinsam erreichten Präfix.

*Lean:* `Research.Grounding.sequence_needs_evidence` · *Geltung:* Gleicher Anfangszustand einschließlich Zufallszustand, Rückmeldung nach jedem Einzelereignis, fester Zeithorizont. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verlangt einen Vergleich der bereits verfügbaren Bilder vor jeder abweichenden Taste.

**KM-368 · LAW · Trennende Interventionen**

> Eine feste Probenfolge genügt zur Bestimmung einer Eigenschaft genau dann, wenn jede Paarung widersprechender Welten mindestens eine andere Antwort liefert.

*Lean:* `Research.Grounding.intervention_criterion` · *Geltung:* Vorgegebene Klasse möglicher Welten und nichtleere Zielmenge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G4 Vorhersage · *Hängt ab von:* KM-363 · *Status:* bewiesen

*NERVA:* Begründet den gekreuzten Vergleich von Tasteneffekt und Ausgangskontext.

**KM-369 · IMP · Fehlende Garantie für unbeobachtete Wirkungen**

> Jeder Vorhersager scheitert in mindestens einer möglichen Welt an einer vorher ungetesteten Abfrage.

*Lean:* `Research.Grounding.no_unrestricted_transfer` · *Geltung:* Alle Wirkungsgesetze sind zulässig, mindestens zwei Ergebnisse sind möglich. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verlangt unabhängige Tests der angenommenen Regel in neuen Verzeichnissen, Schriftarten und Tastenzuordnungen.

**KM-380 · LAW · Identische Eingaben im geschlossenen Kreis**

> Wenn die tatsächlich aufgenommenen Sensorfolgen bis zur Entscheidung gleich sind, stimmen vollständiger Zustand und bisherige Tastenfolge überein.

*Lean:* `Research.PairedMotor.indistinguishable` · *Geltung:* Paarweise gleicher Start, einschließlich Zufallszustand, und dieselbe Übergangsfunktion. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vergleicht die tatsächlich verfügbaren Sensorwerte vor einer Aktion einschließlich aller früheren Reaktionen.

**KM-381 · IMP · Grenze der Wiederholung ohne unterscheidbare Erfahrung**

> Verdeckt der Sensor alle Unterschiede an den in einem Arm erreichten Aktionspräfixen, bleiben die beiden Endzustände und Aktionsfolgen gleich.

*Lean:* `Research.PairedMotor.repetition` · *Geltung:* Beliebig viele endliche Runden mit gleichem Start und anhaltender Kollision in jedem Fenster. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die Suche nach unterscheidbaren Wirkungen vor einer längeren identischen Darbietung.

**KM-382 · LAW · Zusammensetzung selbst erzeugter Einzeltasten**

> Die ausgegebene Folge stimmt genau dann mit dem Prüfwort überein, wenn jede nächste Taste nach den eigenen vorigen Entscheidungen stimmt.

*Lean:* `Research.PairedMotor.sequence_iff` · *Geltung:* Ein physisches Ereignis je Fenster, Ruheschritte als eigene Ereignisse. · *Annahmen:* — · *Ziele:* G3 Assoziation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verlangt eine fortgesetzte Eigenhandlung für den Nachweis der Ausführung einer Folge.

**KM-383 · NEC · Kontext vor einer abweichenden Fortsetzung**

> Bei gleicher aktueller Ansicht und richtig gewählten verschiedenen Fortsetzungen nach gleichem Präfix müssen sich der innere Zustand und mindestens eine frühere Eingabe unterscheiden.

*Lean:* `Research.PairedMotor.branch_requires_context` · *Geltung:* Zwei erfolgreiche Folgen ab identischem Start, beliebig lange und auch unterschiedlich lange Restfolgen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G3 Assoziation, G7 Rekombination · *Hängt ab von:* KM-380, KM-382 · *Status:* bewiesen

*NERVA:* Trennt frühe Kontextbindung von einer bloßen Reaktion auf die letzte Ansicht.

**KM-384 · LAW · Erster unterscheidbarer Zeitpunkt aus zwei Aufzeichnungen**

> Ein Sensorunterschied vor der Grenze existiert genau dann, wenn ein erster Unterschied bei noch gleichem innerem Zustand und gleicher Aktionshistorie auftritt.

*Lean:* `Research.PairedMotor.contrast_iff` · *Geltung:* Synchron indizierte Modellfenster, entscheidbare Gleichheit der Eingaben und vollständige Kopplung am Start. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt ein passives Zählen anhand der beiden tatsächlichen Verläufe.

**KM-385 · IMP · Treffergrenze bei widersprechenden Paarzielen**

> Bei N Paaren mit unvereinbaren Erfolgskriterien und D Paaren mit sensorischem Unterschied bis zur Wahl gelingen höchstens N + D der 2N Einzelprüfungen.

*Lean:* `Research.PairedMotor.paired_budget` · *Geltung:* Gekoppelte Startzustände und Horizonte je Paar, beliebig adaptive Steuerung und externe Bewertung von Zustand und Aktionsfolge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-384 · *Status:* bewiesen

*NERVA:* Eine Überschreitung verlangt eine Prüfung auf zusätzliche Eingaben, abweichende Startzustände oder Fehler der Auswertung.

**KM-386 · IMP · Unbeobachteter Porttausch**

> Eine Vertauschung zweier zuvor unbetätigter Ports lässt den Zustand und die nächste Aktion unverändert.

*Lean:* `Research.PairedMotor.hidden_swap` · *Geltung:* Die Ansicht hängt über die permutierte Wirkungsgeschichte von den Eingaben ab. Es gibt keine weiteren Hinweise auf die Belegung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Wirkung eines erstmals gedrückten Ports kann frühestens im Folgefenster zur Korrektur beitragen.

**KM-387 · NEC · Abdeckung bei vollständiger Identifikation**

> Um jede unbekannte Permutation von K Ports vollständig zu bestimmen, müssen vor der letzten Beobachtung mindestens K−1 verschiedene Ports erprobt sein.

*Lean:* `Research.PairedMotor.coverage` · *Geltung:* Endlich viele Ports mit bijektiver Zuordnung, gleicher Anfangszustand und ausschließlich sichtbare Rückmeldung über die Wirkungsgeschichte. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-386 · *Status:* bewiesen

*NERVA:* Trennt die Vielfalt der eigenen Erfahrungen von der Zahl wiederholter Tastenimpulse.

**KM-388 · SUF · Exakte Abdeckungsschwelle bei eindeutigen Einzelwirkungen**

> Bei injektiv sichtbaren Wirkungen erlaubt eine feste Folge die Bestimmung jeder Portpermutation genau dann, wenn höchstens ein Port fehlt.

*Lean:* `Research.PairedMotor.ideal_layout_iff` · *Geltung:* Feste Einzelproben mit sichtbarer Antwort je Port und freier externer Dekodierung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-363 · *Status:* bewiesen

*NERVA:* Liefert eine ideale Positivkontrolle für die Informationsgrenze. Der neuronale Lernweg bleibt offen.

**KM-389 · LAW · Änderung eines zweiten Abrufs**

> Eine normierte Korrektur verändert den zweiten Abruf um den Fehler des ersten, multipliziert mit dem Anteil der bei beiden Abrufen aktiven Eingänge am ersten Muster.

*Lean:* `Research.FastMemory.interference` · *Geltung:* Binäre Eingänge, rationale Gewichte, lineare Auslese ohne Sättigung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Macht die Störung eines alten Abrufs vor dem Schreiben berechenbar.

**KM-390 · SUF · Einmaliges Überschreiben des aktuellen Musters**

> Eine normierte Korrektur stellt den Zielwert für denselben nichtleeren Eingang unabhängig vom alten Wert her.

*Lean:* `Research.FastMemory.overwrite` · *Geltung:* Isolierte Aktivierung bei exakter Rechnung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-389 · *Status:* bewiesen

*NERVA:* Gibt einen Sollwert für die Kontrolle des numerischen Modells nach jedem Lernschritt an.

**KM-391 · SUF · Erhalt getrennter Eingänge**

> Ein Schreibvorgang verändert den Abruf auf jeder disjunkten Eingangsmenge um genau null.

*Lean:* `Research.FastMemory.untouched` · *Geltung:* Kanalweise getrennte aktive Teilmengen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-389 · *Status:* bewiesen

*NERVA:* Begründet die getrennten Kanäle für gemeinsam auftretende Merkmale.

**KM-392 · LAW · Fehler nach zwei abwechselnden Korrekturen**

> War der zweite Abruf korrekt, skaliert das erneute Schreiben beider Zuordnungen den Fehler des ersten Abrufs mit dem Produkt der beiden Überlappungsanteile.

*Lean:* `Research.FastMemory.alternating` · *Geltung:* Zwei nichtleere Eingänge mit festen Zielwerten. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-389, KM-390 · *Status:* bewiesen

*NERVA:* Erlaubt eine quantitative Prüfung wiederholter Vorführungen.

**KM-393 · SUF · Fehlertoleranz des korrigierten Ausgangs**

> Bei Zielwerten eins und null bleibt die Rangfolge erhalten, wenn beide Messfehler betragsmäßig kleiner als ein Halb sind.

*Lean:* `Research.FastMemory.replay_margin` · *Geltung:* Zwei Ausgangskanäle mit gemeinsamem nichtleerem Eingang, vor einer zusätzlichen Gleichstandstoleranz. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* KM-390 · *Status:* bewiesen

*NERVA:* Trennt die mathematische Korrektur von der Prüfung der Gleitkommarechnung.

**KM-394 · IMP · Grenze linearer Summation ohne konstanten Eingang**

> Haben zwei disjunkte Eingangsmuster jeweils eine positive lineare Differenz der Ausgänge, ist auch die Differenz für ihre Vereinigung positiv.

*Lean:* `Research.FastMemory.superposition_limit` · *Geltung:* Linearer Abruf ohne konstanten Eingang. · *Annahmen:* — · *Ziele:* G3 Assoziation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erklärt ein Scheitern an verschiedenen Antworten auf einzelne und gemeinsame Reize.

**KM-395 · SUF · Gegensätzliche Auswahl mit Koinzidenz**

> Ein zusätzlicher Kanal für die Koinzidenz zweier Eingänge ermöglicht eine positive Differenz für jeden einzelnen und eine negative für beide zusammen.

*Lean:* `Research.FastMemory.pair_expressivity` · *Geltung:* Zwei binäre Eingänge und ein zusätzlicher Koinzidenzkanal. · *Annahmen:* — · *Ziele:* G3 Assoziation, G7 Rekombination · *Hängt ab von:* KM-394 · *Status:* bewiesen

*NERVA:* Rechtfertigt den Versuch mit einer zusätzlichen Zellschicht, ohne Lernerfolg vorauszusetzen.

**KM-396 · IMP · Ununterscheidbare Aufgaben bei gleicher Kodierung**

> Bei gleicher Kodierung kann keine feste deterministische Auslese zwei verschiedene Zielwerte für die beiden Aufgaben erreichen.

*Lean:* `Research.FastMemory.collision` · *Geltung:* Gleicher Zustand bei beiden Abrufen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Macht einen separaten Test auf verlorene Forminformation erforderlich.

**KM-397 · SUF · Abruf nach beliebig vielen Korrekturen und Rückkopplungen**

> Bei einem eigenen Kanal pro Zustand und Operation liefert die Delta-Regel nach jeder Folge von Demonstrationen exakt den Pfad der zuletzt gespeicherten Übergänge und stoppt am ersten unbekannten Übergang.

*Lean:* `Research.FastMemory.feedback_exact` · *Geltung:* Anfangs leere Gewichte, einzelne aktive Bindung, eindeutige Einheitsziele, exakte Rechnung, Rückführung des Gewinners. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G7 Rekombination · *Hängt ab von:* KM-390, KM-391 · *Status:* bewiesen

*NERVA:* Begründet den Vergleich mit einer überschreibbaren Tabelle und trennt Speicherung vom Erlernen der Bindungen.

**KM-398 · LAW · Positive Vorhersage für unbekannte Zeichen**

> Mischt man eine normierte nichtnegative Verteilung mit einer strikt positiven normierten Verteilung und bleibt deren Anteil positiv, dann ist die Mischung normiert und überall positiv.

*Lean:* `Research.FastMemory.smoothed_distribution` · *Geltung:* Endliches Alphabet, rationale Werte und Mischanteil im halboffenen Intervall von null bis eins. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ermöglicht die Auswertung mit logarithmischem Verlust auch bei bisher unbekannten Zeichen.

**KM-399 · LAW · Auswirkung einer lokalen Änderung des Mischgewichts**

> Bewegt sich bei festen Teilvorhersagen der positive Glättungsfaktor zugunsten der besseren Teilvorhersage, sinkt die Wahrscheinlichkeit des beobachteten Zeichens nicht.

*Lean:* `Research.FastMemory.local_gain` · *Geltung:* Ein einzelnes Zeichen, eine Stufe, positive Beobachtungszahl und Artenzahl, rationale Faktoren. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die Richtung der Korrektur. Der erwartete Verlust im Test bleibt eine empirische Frage.

**KM-400 · LAW · Verteilung der Beiträge auf aktive Synapsen**

> Die Zuteilung der verbleibenden Masse vom längsten zum kürzesten Kontext ergibt genau die rekursive Mischung in umgekehrter Reihenfolge, multipliziert mit der anfänglichen Masse.

*Lean:* `Research.FastMemory.allocation_exact` · *Geltung:* Endliche Liste von Gewichten und Vorhersagewerten, rationale Arithmetik. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt eine unabhängige Kontrolle der lokalen Auslese gegen die statistische Rekursion.

**KM-401 · LAW · Vorkommen von Folgezeichen im umgekehrten Text**

> Die Fundstellen eines Kontextes mit festem Folgezeichen stehen in Bijektion zu den Fundstellen des vorangestellten Zeichens mit umgekehrtem Kontext im umgekehrten Text.

*Lean:* `Research.FastMemory.continuation_bijection` · *Geltung:* Endliche Listen, getrennte Fundstellen auch bei Überlappungen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die Zählrichtung des kompakten Textindex. Seine technische Umsetzung wird separat geprüft.

**KM-402 · LAW · Erhalt der Masse beim Folgen eines Verweises**

> Wenn jede Zeile eine nichtnegative Masse bis eins trägt, bleibt bei der Weiterleitung mit Rückbehalt des ungebundenen Anteils die ursprüngliche Gesamtmasse erhalten.

*Lean:* `Research.SequenceMemory.follow_preserves` · *Geltung:* Endliche Menge von Adressen, nichtnegative Ausgangsverteilung und rationale Zahlen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beim nächsten Schritt kann ein bereits erreichter Endwert erhalten bleiben.

**KM-403 · LAW · Erhalt der Zeilengrenzen beim Schreiben**

> Die Mischung eines neuen und eines weitergeleiteten Inhalts mit der bisherigen Zeile bewahrt Nichtnegativität und die Obergrenze eins für jede Zeilensumme.

*Lean:* `Research.SequenceMemory.gated_write_valid` · *Geltung:* Normierter neuer Inhalt und beide Mischgewichte im abgeschlossenen Einheitsintervall. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-402 · *Status:* bewiesen

*NERVA:* Der Speicher bleibt auch nach einer Folge unterschiedlich starker Änderungen lesbar.

**KM-404 · SUF · Normierte Auslese nach zwei Zugriffen**

> Ein zweiter Zugriff mit Rückbehalt und eine normierte Ersatzverteilung für die fehlende Masse ergeben eine nichtnegative normierte Ausgabe.

*Lean:* `Research.SequenceMemory.second_read_complete` · *Geltung:* Gültige Speicherzeilen, normierte nichtnegative Anfrage und Ersatzverteilung. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-402 · *Status:* bewiesen

*NERVA:* Die Ausgabewahrscheinlichkeiten bleiben auch bei fehlender Bindung interpretierbar.

**KM-405 · IMP · Diskrete Auswahl kann den Gewinner ändern**

> Bei zwei aufeinanderfolgenden Schreibstärken von drei Fünfteln und zwei Fünfteln ist der zweite Inhalt stärker. Bei einer Schwelle von einer Hälfte gilt die umgekehrte Reihenfolge.

*Lean:* `Research.SequenceMemory.threshold_reversal` · *Geltung:* Zwei verschiedene Einheitsziele, anfänglich leere Zeile. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erfordert die separate Messung der diskreten Ausführung nach kontinuierlichem Training.

**KM-406 · SUF · Erhalt bisheriger Antworten nach einer Wortschatzerweiterung**

> Ein neuer Wortvektor für außerhalb der Eingabe liegende Wörter lässt die gesamte deterministische Ausgabe auf dieser Eingabe unverändert.

*Lean:* `Research.SequenceMemory.lexical_retention` · *Geltung:* Feste Wortzerlegung und Adressen, unveränderter Leser, kein zusätzlich belegtes Wort in der Eingabe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt ein gezieltes Lernen neuer Wörter mit überprüfbarer Eingrenzung der betroffenen Texte.

**KM-407 · IMP · Gleiche Vektoren können verschiedene Handlungen verdecken**

> Wenn zwei Wörter am selben Platz mit gleicher Adresse und gleichem Eingangsvektor gelesen werden, kann der Leser bei sonst identischer Vorgeschichte keine zwei verschiedenen Adressentscheidungen treffen.

*Lean:* `Research.SequenceMemory.indistinguishable_roles` · *Geltung:* Die Entscheidung verwendet nur die Folge aus Vektoren und Adressen. Die spätere Ersetzung durch Wortformen ist separat zu betrachten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-396 · *Status:* bewiesen

*NERVA:* Begründet den Vergleich mit zwei Verben, die unterschiedliche Ortsangaben erfordern.

**KM-408 · LAW · Normierte Auswahl eines früheren Wortes**

> Die Auswahl einer früheren Wortadresse mit Rückfall auf die aktuelle Wahl ist nichtnegativ und hat Gesamtmasse eins.

*Lean:* `Research.SequenceMemory.refer_valid` · *Geltung:* Endlich viele Adressen, nichtnegative frühere Masse bis eins, normierte aktuelle Auswahl, Tor zwischen null und eins. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein leerer Verweis lässt den aktuellen Satz vollständig zum Zug kommen.

**KM-409 · LAW · Gültige Speicherung eines Satzbezugs**

> Eine graduelle Übernahme einer neuen Wortwahl erhält Nichtnegativität und die Obergrenze eins für die bisherige Bezugsmasse.

*Lean:* `Research.SequenceMemory.save_valid` · *Geltung:* Bisherige Masse zwischen null und eins, normierte Wahl und Mischgewicht im Einheitsintervall. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt wiederholte Übernahme einer Wortadresse in den nächsten Satz.

**KM-410 · IMP · Keine direkte Änderung ohne angesprochenen Schlüssel**

> Kommt eine Adresse bei keinem aktivierten Schreibvorgang als Schlüssel vor, ist ihre direkte Bindung nach der gesamten Folge unverändert.

*Lean:* `Research.SequenceMemory.absent_key_unchanged` · *Geltung:* Diskrete Ersetzungen einzelner Ziele. Indirekte Pfade können sich ändern. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begrenzt den direkten Schreibzugriff bei Sätzen, in denen eine Person nur durch ein Pronomen vertreten ist.

**KM-411 · SUF · Gezielte Änderung einer übernommenen Adresse**

> Ein einzelner Schreibvorgang mit der übernommenen Adresse setzt ihr direktes Ziel und lässt alle anderen direkten Einträge gleich.

*Lean:* `Research.SequenceMemory.reference_changes_only_key` · *Geltung:* Diskreter Einzelschritt, Adresse und Ziel vorab gewählt. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Motiviert die Kontrolle mit der Frage nach einer dritten Person.

**KM-412 · LAW · Fortschreiben des besten offenen Anfangs**

> Für einen gemeinsamen nichtnegativen Abklingfaktor und denselben additiven Strom bleibt ein stärkster offener Anfang unter den fortgesetzten Anfängen maximal.

*Lean:* `Research.PassageMemory.preserve_step` · *Geltung:* Rationale Ladungen und ein Puls mit getrennten Werten für Beginn, Fortsetzung, Abschluss und Einzelwort. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beim Lesen genügt ein Vergleich zwischen einem neuen und dem stärksten bisherigen Anfang.

**KM-413 · SUF · Vollständiger Höchstwert in einem Durchgang**

> Zwei fortlaufende Werte liefern die Maxima der offenen und aller abgeschlossenen Textstellen einschließlich der Einwortantworten.

*Lean:* `Research.PassageMemory.streaming_exact` · *Geltung:* Nichtleerer Strom, gemeinsame nichtnegative Abklingrate, keine Schwellenüberschreitung und exakte rationale Arithmetik. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-412 · *Status:* bewiesen

*NERVA:* Der Entscheidungsteil braucht keine Tabelle sämtlicher Textstellen.

**KM-414 · LAW · Anzahl der möglichen Textstellen je Schritt**

> Ein zusätzlicher Impuls vergrößert die Zahl offener Anfänge um eins und die Zahl der fertigen Kandidaten um die neue Zahl offener Anfänge.

*Lean:* `Research.PassageMemory.candidate_counts` · *Geltung:* Alle Textstellen mit mindestens einem Wort werden gezählt, auch bei gleichen Potenzialen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erklärt den Größenunterschied zwischen vollständiger Tabelle und fortlaufender Auswahl.

**KM-415 · IMP · Negativer Faktor kehrt die Reihenfolge um**

> Ein negativer Faktor lässt den vormals schwächeren Anfang mit Wert null den stärkeren mit Wert eins überholen.

*Lean:* `Research.PassageMemory.negative_decay_reverses` · *Geltung:* Zwei mögliche alte Ladungen und derselbe additive Eingang. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begrenzt die Übertragbarkeit der Reduktion auf andere Zellregeln.

**KM-416 · IMP · Eine Einzelwortwertung darf nicht weiterwirken**

> Eine auf das nächste Wort übertragene Einzelwortwertung kann einen zu hohen Antwortwert ergeben. Im Beispiel steigt der Wert von 21 auf 25.

*Lean:* `Research.PassageMemory.singleton_leak` · *Geltung:* Konkrete Folge aus zwei Impulsen mit Abklingfaktor eins. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Abschluss wird an einer Kopie des Zellzustands geprüft.

**KM-417 · SUF · Erhalt zweier konkurrierender Textstellen**

> Stimmen die bis zwei gekappten Anzahlen oberhalb jeder monotonen binären Prüfung überein, bleibt dies nach dem nächsten gemeinsamen Impuls für offene und fertige Kandidaten erhalten.

*Lean:* `Research.PassageMemory.two_step` · *Geltung:* Gemeinsame nichtnegative Abklingrate. Beide Listen zählen auch gleiche Werte mehrfach. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt eine zweite Antwort mit gleichem Ende und anderem Anfang im Vergleich.

**KM-418 · SUF · Stabilität bei bekannter Fehlergrenze**

> Ein Vorsprung über dem Doppelten einer gegebenen Fehlergrenze erhält den strengen Vergleich zweier Werte bei entsprechenden einseitigen Störungen.

*Lean:* `Research.PassageMemory.margin_preserves` · *Geltung:* Rationale Größen und separat nachgewiesene Schranken der Störungen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die gemessene Differenz allein liefert keine Garantie für Rundung oder Inhalt.

**KM-419 · LAW · Begrenzte lokale Verstärkung**

> Liegt ein Gewichtsangebot im selben Intervall wie das alte Gewicht, bleibt der gedämpfte Schritt darin.

*Lean:* `Research.PlasticMemory.preserves_interval` · *Geltung:* Rationale Gewichte nach der Begrenzung des nativen Schritts. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Dämpfung bewahrt den zulässigen Bereich.

**KM-420 · LAW · Ende des vorübergehenden Schutzes**

> Ab der dritten von null verschiedenen Änderung derselben Richtung gilt bei jedem zulässigen Ausgangszähler wieder der volle Faktor.

*Lean:* `Research.PlasticMemory.full_after_two` · *Geltung:* Ganzzahliger Zähler zwischen −3 und 3, durchgehend gleiches Vorzeichen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der lokale Schutz kann einen andauernden Gegenimpuls nur vorübergehend abschwächen.

**KM-421 · LAW · Zwei tatsächlich gedämpfte Änderungen**

> Am positiven Anschlag wirken zwei negative Vorschläge mit Faktor ein Viertel, der dritte mit Faktor eins.

*Lean:* `Research.PlasticMemory.tight_release` · *Geltung:* Anfangszähler drei, drei entgegengesetzte Schritte. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke von zwei kann erreicht werden.

**KM-422 · SUF · Vorübergehend erhaltene Schwelle**

> Ein hinreichend großer anfänglicher Abstand bewahrt ein Gewicht bei zwei negativen Vorschlägen oberhalb der Schwelle.

*Lean:* `Research.PlasticMemory.first_two_preserve` · *Geltung:* Zähler drei, beide Verringerungen zusammen kleiner als das Vierfache des anfänglichen Abstands. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke betrifft einen Kontakt. Die Gesamtentscheidung hängt von allen aktiven Kontakten ab.

**KM-423 · IMP · Kein Umlernen bei endgültiger Sperre**

> Ein positiv gesperrtes Gewicht bleibt bei jeder endlichen Folge von Angeboten positiv.

*Lean:* `Research.PlasticMemory.sealed_never_reverses` · *Geltung:* Dauerhafte Sperre bei Zähler drei, positives Ausgangsgewicht. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein endgültig eingefrorener Kontakt kann selbst keine Umkehr leisten.

**KM-424 · IMP · Ununterscheidbare Störung und Umkehr**

> Identische innere Zustände können bei derselben deterministischen Abfrage keine entgegengesetzten Anforderungen zugleich erfüllen.

*Lean:* `Research.PlasticMemory.incompatible_targets` · *Geltung:* Gleicher Zustand und gleiche binäre Abfrage vor weiterer Information. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Weitere Beobachtungen oder Kontext können die Mehrdeutigkeit auflösen.

**KM-425 · LAW · Anteil geteilter Reizkanäle**

> Bei partieller Überlappung sinkt der Anteil gemeinsam aktiver Kanäle durch Ergänzung aller ungeordneten Paare.

*Lean:* `Research.PlasticMemory.overlap_fraction` · *Geltung:* Gleich große Mengen mit positivem, echtem Schnitt. Die Anzahl zusätzlicher Kanäle ist die Zahl der Zweierkombinationen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Weniger relative Überlappung kann Interferenz mindern. Eine höhere Leistung folgt daraus allein noch nicht.

**KM-426 · LAW · Obergrenze beim Lesen**

> Der fertige Wert eines Absatzes überschreitet seinen Suchwert nie.

*Lean:* `Research.DocumentMemory.upper_bound` · *Geltung:* Ganzzahlige Werte und nichtnegativer Abzug. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch bei negativen Endwerten lässt sich eine Obergrenze verwenden.

**KM-427 · SUF · Sicherer Abschluss der Quellensuche**

> Erreicht der bisher beste Wert den nächsten Suchwert, ändert die restliche Liste den gewählten Absatz nicht mehr.

*Lean:* `Research.DocumentMemory.certified` · *Geltung:* Absteigende Suchwerte und Vorrang des früheren Treffers bei Gleichstand. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Prüfung kann exakt an der Grenze anhalten.

**KM-428 · LAW · Gleichheit der ausgewählten Quelle**

> Selektives Lesen bis zum sicheren Abschluss und vollständiges Lesen wählen denselben Datensatz.

*Lean:* `Research.DocumentMemory.selective_exact` · *Geltung:* Endliche sortierte Restliste, unveränderliche Bewertungen und keine weitere Lesegrenze. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Identität des Gewinners bleibt erhalten.

**KM-429 · NEC · Schärfe der Leseschranke**

> Übersteigt der nächste Suchwert das bisherige Maximum, lässt ein Abzug von null einen streng besseren Endwert zu.

*Lean:* `Research.DocumentMemory.sharp` · *Geltung:* Es wird ausschließlich die Nichtnegativität des Abzugs vorausgesetzt. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Stärkere Garantien benötigen zusätzliche Information über die ungelesenen Absätze.

**KM-430 · LAW · Fortsetzung mit einem einzelnen Treffer**

> Nach einem gelesenen Anfang genügt dessen Sieger als Startwert für die restliche Suche.

*Lean:* `Research.DocumentMemory.after_prefix` · *Geltung:* Absteigend geordneter Rest und feste Bewertungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Fortsetzung muss die gelesenen Texte nicht erneut betrachten.

**KM-431 · LAW · Restunsicherheit bei begrenztem Lesen**

> Der noch mögliche Gewinn an Modellwert ist höchstens der positive Teil der Differenz zwischen nächstem Suchwert und jetzigem Gewinnerwert.

*Lean:* `Research.DocumentMemory.residual` · *Geltung:* Geordnete Restliste mit mindestens einem ungelesenen Kandidaten. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke quantifiziert einen Wertabstand. Der Wortlaut bleibt eine gesonderte empirische Frage.

**KM-432 · IMP · Eine feste Lesezahl kann den Sieger verfehlen**

> Zu jeder Zahl weiterer gelesener Absätze existiert nach dem Starttreffer eine sortierte Liste, auf der genau der nächste Absatz einen strikt höheren Endwert besitzt.

*Lean:* `Research.DocumentMemory.cap_can_fail` · *Geltung:* Beliebige Listenlänge mit zulässigen ganzzahligen Suchwerten und Abzügen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein erzwungener Abbruch muss getrennt vom nachgewiesenen Abschluss erfasst werden.

**KM-433 · LAW · Obere Schranke aus geordneten Schwellen**

> Bei drei Schwellen je unbekannter Eingabe begrenzt die Summe der jeweils günstigsten Anfangssummen mit festem Anteil und Fehlerspielraum den gesamten Antrieb.

*Lean:* `Research.DocumentMemory.drive_bound` · *Geltung:* Ganzzahlige Beiträge mit gemeinsamem Maßstab und einseitiger Fehlergrenze. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Teil des Prüfsignals lässt sich abschätzen, bevor die genaue Textstelle bekannt ist.

**KM-434 · LAW · Richtung des abgerundeten Abzugs**

> Ein höherer Antrieb kann den begrenzten und ganzzahlig abgerundeten Abzug nicht erhöhen.

*Lean:* `Research.DocumentMemory.deduction_antitone` · *Geltung:* Positiver gemeinsamer Nenner und nichtnegative Stärke des Abzugs. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Obergrenze für den Antrieb liefert eine Untergrenze für den Abzug.

**KM-435 · SUF · Einzelne Quelle ohne endgültiges Lesen auslassen**

> Schlägt eine Quelle selbst mit der günstigen Schätzung den bisherigen Treffer nicht, bleibt der spätere Gesamtsieger bei ihrem Weglassen unverändert.

*Lean:* `Research.DocumentMemory.omit_one` · *Geltung:* Geordnete Schwellen, feste Bewertungen, überdeckter Rechenfehler und Vorrang des früheren Treffers. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Einzelprüfung benötigt keine Umsortierung der verbleibenden Texte.

**KM-436 · LAW · Begrenzte Übereinstimmung von Fundstellen**

> Die doppelte Schnittgröße geteilt durch die Summe der beiden Größen liegt im geschlossenen Einheitsintervall.

*Lean:* `Research.ContextMemory.dice_range` · *Geltung:* Endliche Mengen von Textpositionen mit der Lean-Konvention für Division durch null. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die gewichtete Stimme kann höchstens ihre zugewiesene Masse beitragen.

**KM-437 · LAW · Halbierte Fehlerschranke bei erhaltener Masse**

> Weichen zwei gleich große Gesamtmassen in jedem Einzelgewicht um höchstens e ab, beträgt der Zuwachs des gewichteten Nutzens höchstens die halbe Anzahl der Gewichte mal e.

*Lean:* `Research.ContextMemory.mass_error` · *Geltung:* Endlich viele gleich indizierte Stimmen und Nutzen zwischen null und eins. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Ausgleich der ganzzahligen Stimmen verbessert die garantierte Schranke.

**KM-438 · LAW · Wertverlust der gewählten Antwort**

> Eine nach Rundung bevorzugte Antwort liegt im ursprünglichen erwarteten Nutzen höchstens um die Summe der Einzelgewichtsgrenzen und einen Abrundungsschritt zurück.

*Lean:* `Research.ContextMemory.regret` · *Geltung:* Dieselbe Kandidatenmenge, normierte Stimmen und Abrundung der Überlappungen auf ein gemeinsames Raster. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Änderung des internen Nutzens lässt sich vor der Auswertung begrenzen.

**KM-439 · SUF · Konkrete Rundungsgrenze der Leseschaltung**

> Bei höchstens 64 Stimmen mit Gewichtsfehler bis 1/8192 und Abrundungsschritt 1/2048 beträgt der Ausdruck für den Wertverlust höchstens 17/2048.

*Lean:* `Research.ContextMemory.circuit_budget` · *Geltung:* Rationale Berechnung der Schranke für die vorgegebenen beiden Raster. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schwelle beschreibt die Rundung bei festgehaltenen Kandidaten.

**KM-440 · LAW · Vorteil neu kombinierter Intervallgrenzen**

> Bei zwei gleich gewichteten Dreierintervallen mit einem gemeinsamen Randwort erzielt ihre Vereinigung 3/4 und jede einzelne Stelle 2/3 mittlere Überlappung.

*Lean:* `Research.ContextMemory.recombination` · *Geltung:* Die beiden Intervalle umfassen die Positionen null bis zwei und zwei bis vier. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die gemeinsame Wahl kann einen neuen wörtlichen Ausschnitt hervorbringen.

**KM-441 · IMP · Eine längere Antwort ist nicht immer vorzuziehen**

> Bei denselben überlappenden Dreierintervallen und Gewichten drei zu eins schlägt die erste Stelle deren Vereinigung.

*Lean:* `Research.ContextMemory.weighted_counterexample` · *Geltung:* Zwei konkrete Dreierintervalle und rationale Gewichte. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine automatische Ausweitung auf die äußersten Grenzen wäre unbegründet.

**KM-442 · SUF · Rang erhaltender gemeinsamer Schritt**

> Mindestens k strikt stärkere Öffnungen bleiben nach derselben positiv affinen Umrechnung strikt stärker als die verworfene Öffnung.

*Lean:* `Research.ContextMemory.keep_ahead` · *Geltung:* Rationale Werte, positiver gemeinsamer Faktor, gleiche additive Eingabe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Behalten der stärksten offenen Stellen ist bei gemeinsamen Folgeeingängen begründbar.

**KM-443 · SUF · Wirkung ausgelassener Vorschläge begrenzen**

> Übertrifft der mit der behaltenen Masse gewichtete Vorsprung die ausgelassene Masse, kann der verbleibende Anteil den Sieger nicht ändern.

*Lean:* `Research.ContextMemory.omitted_mass` · *Geltung:* Vergleich zweier fester Antworten mit unbekannten Restnutzen zwischen null und eins. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Ausschluss schwächerer Vorschläge ist eine eigene Fehlerquelle.

**KM-444 · IMP · Wenig Restmasse kann die Wahl ändern**

> Bereits ein ausgelassener Anteil von einem Zehntel kann einen ursprünglichen Vorsprung von einem Zehntel umkehren.

*Lean:* `Research.ContextMemory.excluded_can_flip` · *Geltung:* Existenzbeispiel mit rationalen Nutzenwerten. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Rundungsgrenze allein sagt nichts über die Güte der Vorauswahl.

**KM-445 · LAW · Zeitpunkt des Umschaltens**

> Eine durchgehende Folge für denselben Gegenkandidaten wechselt nach genau so vielen Beobachtungen wie die aktuelle Schutzstärke.

*Lean:* `Research.EditMemory.run_length` · *Geltung:* Feste positive Schwelle, anfangs kein anderer Vorschlag. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Wartezeit lässt sich in Beobachtungen angeben.

**KM-446 · IMP · Echte Änderung und Ausreißer**

> Eine einzige Entscheidung kann zwei verschiedene Zielantworten nicht zugleich treffen.

*Lean:* `Research.EditMemory.ambiguous` · *Geltung:* Identischer Informationsstand für beide möglichen Erklärungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Für sofortige Korrekturen ist die ausdrückliche Anweisung informativ.

**KM-447 · LAW · Abnahme des alten Vorsprungs**

> Die Vorhersage eines symmetrischen Wechsels multipliziert die Differenz der Massen mit eins minus zweimal die Wechselrate.

*Lean:* `Research.EditMemory.contrast` · *Geltung:* Zwei Zustände und rationale Gewichte. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei häufigem Wechsel hat die Vorgeschichte geringeren Einfluss.

**KM-448 · LAW · Entscheidung nach einer Gegenmeldung**

> Nach einer Meldung für B liegt dessen Masse mindestens gleichauf genau dann, wenn vor der Meldung seine prognostizierte Masse mindestens die Fehlerrate mal die Gesamtmasse erreicht.

*Lean:* `Research.EditMemory.flip_criterion` · *Geltung:* Zwei Zustände und symmetrischer Beobachtungsfehler. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schutz kann mit der bisherigen Verlässlichkeit variieren.

**KM-449 · SUF · Eine Meldung reicht aus**

> Ist die Fehlerrate höchstens die Wechselrate und diese höchstens ein Halb, liegt der gemeldete Zustand nach der Aktualisierung mindestens gleichauf.

*Lean:* `Research.EditMemory.sufficient_switch` · *Geltung:* Nichtnegative Ausgangsmassen im symmetrischen Zweizustandsmodell. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unter diesen Bedingungen ist sofortige Übernahme eine optimale Wahl.

**KM-450 · LAW · Erwartete richtige Masse**

> Die jeweils wahrscheinlichere Antwort nach der Meldung erzielt mindestens die erwartete richtige Masse der ungeprüften Übernahme.

*Lean:* `Research.EditMemory.copy_bound` · *Geltung:* Korrekte Vorhersagemassen und symmetrischer Beobachtungskanal. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Vergleich betrifft den Erwartungswert beim richtigen Modell.

**KM-451 · SUF · Vorteil durch Zurückhalten**

> Liegt die vorhergesagte Masse von B unter der Fehlerrate mal Gesamtmasse, ist die erwartete richtige Masse bei optimaler Wahl strikt größer als beim Kopieren der Meldung.

*Lean:* `Research.EditMemory.strict_gain` · *Geltung:* Rationale Vorhersage im symmetrischen Modell mit bekannten Parametern. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei stabiler Lage und unzuverlässiger Beobachtung kann Zurückhaltung helfen.

**KM-452 · SUF · Endliche Auflösung einer Entscheidung**

> Bei zwanzig Beiträgen mit je höchstens 1/2097152 Fehler kostet eine Entscheidung nach dem gerundeten Vorzeichen höchstens 10/1048576 richtige Masse.

*Lean:* `Research.EditMemory.finite_choice` · *Geltung:* Festgehaltene wahre Massendifferenz, beliebige Entscheidung bei Gleichstand. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die abschließende Rundung ist getrennt von Schätzfehlern begrenzt.

**KM-453 · IMP · Eine Wechselhäufigkeit genügt nicht**

> Wechselrate drei Achtel ohne Beobachtungsfehler und Wechselrate null bei einem Viertel Fehler liefern dieselbe Wahrscheinlichkeit verschiedener aufeinanderfolgender Meldungen.

*Lean:* `Research.EditMemory.one_lag_ambiguous` · *Geltung:* Unabhängige symmetrische Fehler im binären Modell. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine reine Zählung der Änderungen kann beide Fälle verwechseln.

**KM-454 · SUF · Zwei exakte zeitliche Zusammenhänge**

> Sind die angenommenen Gleichungen der beiden Korrelationen erfüllt und die erste von null verschieden, ergibt das Verhältnis die Wechselrate.

*Lean:* `Research.EditMemory.two_lags` · *Geltung:* Exakte Modellmomente bei zeitlich festen Raten. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zusätzliche zeitliche Information kann die beiden Ursachen trennen.

**KM-455 · LAW · Umverteilung ohne Änderung der Antwortmassen**

> Wird für eine Antwort derselbe Anteil jeder Hypothese gleichmäßig unter zwanzig Hypothesen verteilt, bleibt die Summe für diese Antwort erhalten.

*Lean:* `Research.EditMemory.marginal` · *Geltung:* Exakte rationale Rechnung vor der nächsten Beobachtung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Einschätzung der Quelle lässt sich ändern, ohne direkt die bevorzugte Antwort zu ändern.

**KM-456 · LAW · Abbau der Unterschiede zwischen Hypothesen**

> Die Differenz zweier Massen derselben Antwort wird beim Umverteilen mit eins minus dem verteilten Anteil multipliziert.

*Lean:* `Research.EditMemory.contraction` · *Geltung:* Ein Umverteilungsschritt vor der nächsten Beobachtung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Umlernrate bestimmt, wie stark die Verteilung die Vergangenheit bewahrt.

**KM-457 · SUF · Erholung einer verdrängten Hypothese**

> Bei Masse ab 1/1280, Übergangswahrscheinlichkeit zwischen 1/128 und 1/2 und zulässiger Beobachtung bleibt der Anteil nach Normierung mindestens 1/163840.

*Lean:* `Research.EditMemory.recover_posterior` · *Geltung:* Nichtnegative Zustandsmassen, Fehlerquote im Einheitsintervall, positive Normierung höchstens eins. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei Umverteilung von 1/64 der Gesamtmasse kann eine Hypothese wieder Einfluss gewinnen.

**KM-458 · LAW · Wahrscheinlichkeit einer ganzen Folge unter drei Lerngeschwindigkeiten**

> Die gemeinsame Vorhersage mit anfangs gleichen Gewichten gibt jeder beobachteten Folge mindestens ein Drittel der Wahrscheinlichkeit der besten einzelnen Bank.

*Lean:* `Research.EditMemory.sequence_bound` · *Geltung:* Positive bedingte Wahrscheinlichkeiten für jedes beobachtete Symbol und jede der drei Banken, exakte rationale Arithmetik. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke betrifft die Meldungen und liefert keine Garantie für die verdeckten richtigen Antworten.

**KM-459 · SUF · Aktualisieren der Normalgleichung**

> Die rekursive Gewichtskorrektur erfüllt die um ein Lernbeispiel erweiterte Normalgleichung, wenn die bisherigen Gleichungen und die angenommene inverse Wirkung gelten.

*Lean:* `Research.EditMemory.online_normal` · *Geltung:* Komponentenweise Identität mit positivem Nenner in rationaler Arithmetik. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Adressfreigabe kann Korrekturen fortlaufend einbeziehen.

**KM-460 · SUF · Aktualisieren der inversen Matrix**

> Die Korrektur der inversen Matrix um ein äußeres Produkt bewahrt das vorausgesetzte Produkt mit der Einheitsmatrix nach Erweiterung der Eingabestatistik.

*Lean:* `Research.EditMemory.online_inverse` · *Geltung:* Komponentenweise Identität bei bisher inverser Matrix und positivem Nenner. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Für die fortlaufende Regression genügt die gemeinsame Eingabestatistik.

**KM-461 · SUF · Robuste Freigabe mit 34 Eingängen**

> Bei absolutem Beitragsfehler höchstens ein halb bleibt die Entscheidung an derselben Schwelle erhalten, wenn der wahre Wert mehr als 17 darunter oder mindestens 17 darüber liegt.

*Lean:* `Research.EditMemory.online_readout` · *Geltung:* Skalierte Werte für 34 Eingänge bei unveränderter Schwelle. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage trennt Rundungsfehler von der Wahl einer neuen Freigabeschwelle.

**KM-462 · LAW · Schreiben in acht Plätze**

> Bis zur Gesamtlänge acht hängen aufeinanderfolgende Schreibvorgänge ihre Einträge in der ursprünglichen Reihenfolge an.

*Lean:* `Research.WorkingMemory.write_order` · *Geltung:* Liste ohne zwischenzeitlichen Abruf. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wiederholte Buchstaben bleiben getrennte Einträge.

**KM-463 · LAW · Überlauf des Arbeitsspeichers**

> Beim neunten Eintrag entfällt genau der älteste der acht bisherigen Einträge.

*Lean:* `Research.WorkingMemory.overflow` · *Geltung:* Voll belegte Warteschlange. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Folgen ab neun Zeichen benötigen eine zusätzliche Strategie.

**KM-464 · LAW · Präfix des Abrufs**

> Nach t Schritten entspricht die Ausgabe dem Präfix der Länge t in der gewählten Richtung oder der leeren Folge bei Verwerfen.

*Lean:* `Research.WorkingMemory.read_order` · *Geltung:* Gültige Richtungswahl, ein Abruf pro Schritt bis zur Leerung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Reihenfolge des Abrufs kann unabhängig von der Wahrnehmung geprüft werden.

**KM-465 · SUF · Vollständiger verzögerter Abruf**

> Acht oder mehr Abrufschritte genügen nach dem Schreiben von bis zu acht Symbolen für die durch den Hinweis bestimmte Ausgabe.

*Lean:* `Research.WorkingMemory.complete` · *Geltung:* Fehlerfreie Symbole, anfangs leer und keine weiteren Schreibvorgänge. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Beweis beschreibt die diskrete Auftragsausführung.

**KM-466 · IMP · Information über die Richtung**

> Bei einem Wort, das von seiner Umkehrung abweicht, verfehlt jede feste Antwort mindestens einen der beiden Leserichtungsaufträge.

*Lean:* `Research.WorkingMemory.need_cue` · *Geltung:* Derselbe Antwortwert in beiden Fällen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der spätere Hinweis muss für mindestens einen Auftrag eine Entscheidung ändern.

**KM-467 · IMP · Zustände für exakte Wiedergabe**

> Die exakte Wiedergabe aller Folgen aus acht Zeichen über einem Alphabet mit 26 Zeichen erfordert mindestens 208827064576 verschiedene zugängliche Zustände.

*Lean:* `Research.WorkingMemory.capacity` · *Geltung:* Deterministischer Abruf ohne weitere wortabhängige Eingaben bei endlichem Gesamtzustand. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke umfasst alle für die Ausgabe nutzbaren Teilsysteme.

**KM-468 · IMP · Untergrenze der Bitzahl**

> Für 208827064576 mögliche Zustände sind bei einer Darstellung mit fester Bitzahl mindestens 38 Bit erforderlich.

*Lean:* `Research.WorkingMemory.bits` · *Geltung:* Binäre Kodierung ohne Fehler und ohne Nebeninformation. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Test an zwölf Wörtern kann diese allgemeine Speicherkapazität nicht nachweisen.

**KM-469 · SUF · Erhalt eines ganzzahligen Abstands**

> Bis zu 32 Schritte erhalten eine strenge Rangfolge, wenn der anfängliche Abstand mindestens eins plus viermal der Schrittzahl beträgt.

*Lean:* `Research.WorkingMemory.horizon` · *Geltung:* Pro Schritt Multiplikation mit 63/64 und Runden gegen null. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei hinreichendem Abstand bleibt der Konkurrent trotz Abklingen zurück.

**KM-470 · SUF · Stabile Wahl unter 26 Motoren**

> Ein Vorsprung von mindestens 129 ganzzahligen Einheiten gegen jeden anderen Buchstaben erhält den eindeutigen Sieger für bis zu 32 Schritte.

*Lean:* `Research.WorkingMemory.preserve` · *Geltung:* Nur Abklingen und Rundung, ohne neue Eingänge in diesen Platz. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Diese Schranke ist direkt an den gemessenen Projektionswerten prüfbar.

**KM-471 · LAW · Längste belegte Spur**

> Bei höchstens sieben späteren Einträgen, sechzehn Warteschritten, einem Hinweis und bis zu acht Ausgabeschritten dauert die Speicherung höchstens 32 Schritte.

*Lean:* `Research.WorkingMemory.window` · *Geltung:* Zeitplan der verzögerten Buchstabenaufgabe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Altersgrenze verbindet den Zeitplan mit der Stabilitätsaussage.

**KM-472 · LAW · Schwellen der visuellen Eingabe**

> Bei Schwellen 16, 48, 80 und weiter in Schritten von 32 ist die Zahl erreichter Stufen der kleinere Wert aus Stufenzahl und abgerundetem Quotienten (x+16)/32.

*Lean:* `Research.VisualReader.level_count` · *Geltung:* Ganzzahlige Dunkelwerte ab null. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Vergleichsmodell kann die Impulsstufen direkt berechnen.

**KM-473 · SUF · Genauigkeit eines Dunkelwerts**

> Bei acht Stufen liegt der mit 32 multiplizierte Stand höchstens 16 über und höchstens 15 unter dem ursprünglichen Wert.

*Lean:* `Research.VisualReader.pixel_error` · *Geltung:* Ein Eingabewert von 0 bis 255. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Bildquantisierung lässt sich von Fehlern der Zeichenausgabe trennen.

**KM-474 · LAW · Bilanz eines Helligkeitswechsels**

> Die Summe der positiven und negativen Schwellenübertritte ist gleich der Differenz beider Stufenstände.

*Lean:* `Research.VisualReader.net_count` · *Geltung:* Beliebige Zahl von Schwellen und zwei benachbarte Spalten. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Übergang lässt sich auf zwei unabhängige Arten prüfen.

**KM-475 · LAW · Rekonstruktion einer Zeile**

> Die fortlaufende Integration aller vorzeichenbehafteten Helligkeitswechsel reproduziert die diskrete Stufe jeder Spalte der Zeile.

*Lean:* `Research.VisualReader.raster` · *Geltung:* Acht Stufen, anfangs null und alle Eingaben im Bytebereich. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Verarbeitung kann ausschließlich aus den positiven und negativen Impulsen gespeist werden.

**KM-476 · IMP · Verlust von Helligkeitsinformation**

> Die verschiedenen Werte 16 und 47 lösen aus jedem gleichen Vorgänger dieselbe Nettobilanz aus.

*Lean:* `Research.VisualReader.lost_information` · *Geltung:* Acht feste Helligkeitsstufen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die ursprüngliche Intensität ist aus der Impulszahl allein nicht immer rekonstruierbar.

**KM-477 · LAW · Gleiche Zeichen und Leertakt**

> Zwei unmittelbar gleiche Klassen ergeben ein Zeichen. Durch eine Leerstelle im Klassenpfad getrennt ergeben sie zwei.

*Lean:* `Research.VisualReader.repeated` · *Geltung:* Anfangs leere Klasse, ohne Änderung der beiden sichtbaren Zeichen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein einzelner Leertakt beeinflusst die Wiedergabe von Doppelbuchstaben.

**KM-478 · IMP · Mindestzeit einer Zeichenfolge**

> Jeder ausgegebene Buchstabe benötigt einen Platz im Klassenpfad und jedes identische Nachbarpaar einen zusätzlichen Platz.

*Lean:* `Research.VisualReader.lower` · *Geltung:* Dekodierung mit Unterdrückung direkt aufeinanderfolgender gleicher Klassen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kurze Bildstreifen können bereits aus zeitlichen Gründen ungeeignet sein.

**KM-479 · LAW · Exakt erreichbare Textlängen**

> Ein Text ist bei vorgegebener Dauer genau dann durch einen Klassenpfad darstellbar, wenn die Dauer den Bedarf an Zeichen und Trennschritten deckt.

*Lean:* `Research.VisualReader.feasible` · *Geltung:* Beliebiger vorheriger Klassenzustand und frei wählbare Pfade. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Kriterium ist notwendig und hinreichend für die Darstellbarkeit.

**KM-480 · LAW · Breite bei Spaltenschritt drei**

> Bei einem Ausgabefenster je drei Spalten ist ein Wort genau dann darstellbar, wenn die Spaltenzahl plus zwei mindestens dem Dreifachen des Taktbedarfs entspricht.

*Lean:* `Research.VisualReader.width` · *Geltung:* Am Zeilenanfang leere Klasse, Spaltenzahl einschließlich Rand. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zulässigkeitsprüfung des Unterrichts hat einen exakten Grenzwert.

**KM-481 · SUF · Rundungsfehler der visuellen Projektion**

> Bei Rundung beider Faktoren jedes Eingangs und des Offsets um höchstens ein halb ist der vierfache absolute Gesamtfehler höchstens zwei plus die Summe der lokalen Fehlerbudgets.

*Lean:* `Research.VisualReader.projection_error` · *Geltung:* Rationale skalierte Ströme und endliche Zahl der Eingänge. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke lässt sich aus den abgerundeten oder aufgerundeten Größen bestimmen.

**KM-482 · SUF · Stabile Wahl einer Zeichenklasse**

> Übersteigt der vierfache Vorsprung gegen jeden Konkurrenten die Summe beider Fehlerbudgets, bleibt der Sieger nach der Störung eindeutig.

*Lean:* `Research.VisualReader.stable` · *Geltung:* Alle Klassen halten die jeweiligen Schranken des vierfachen Fehlers ein. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die tatsächlich gemessenen Zeichenentscheidungen können einzeln abgesichert werden.

**KM-483 · SUF · Wertebereich der ganzzahligen Ausgabe**

> Bei Zustandsbeträgen bis 16384 und ausreichend begrenzter absoluter Gewichtsmasse einschließlich Bias bleibt der Betrag der Projektion höchstens 2147483647.

*Lean:* `Research.VisualReader.no_overflow` · *Geltung:* Die Bedingung an die Zeile wird vor der Auswertung geprüft. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Ausgaberechnung passt für diese Zeile in einen vorzeichenbehafteten 32-Bit-Wert.

**KM-484 · LAW · Integration über ein beliebiges Fenster**

> Die Stufe am rechten Fensterrand ergibt sich aus der Stufe links und der Summe der vorzeichenbehafteten Impulszahlen.

*Lean:* `Research.VisualReader.recover` · *Geltung:* Ein unabhängiger Zeilenkanal mit acht Schwellen und lückenloser Übertragung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein einzelner Anfangswert genügt für die Rekonstruktion aus lokalen Änderungen.

**KM-485 · IMP · Kleinster garantierter Fehler ohne Anfangswert**

> Ein Schätzer aus einem Fenster von Änderungen kann für alle Bytefolgen genau dann einen absoluten Fehler von höchstens r Stufen garantieren, wenn r mindestens vier ist.

*Lean:* `Research.VisualReader.window_bound` · *Geltung:* Beliebige feste Fensterlänge, unbekannter Eingangswert, ganzzahlige Schätzung der Endstufe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch ein längeres lokales Fenster ohne Vorzustand kann die Mehrdeutigkeit flacher Verläufe nicht ausschließen.

**KM-486 · LAW · Exakte Mindestzahl gespeicherter Stufen**

> Die Endstufe lässt sich für alle Bytefolgen genau dann aus einer gespeicherten Information über den Eingangswert und den Änderungen gewinnen, wenn mindestens neun Speicherzustände zur Verfügung stehen.

*Lean:* `Research.VisualReader.state_bound` · *Geltung:* Ein unabhängiger Zeilenkanal, beliebige feste Fensterlänge, deterministischer Speicher und Ausleser. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-484 · *Status:* bewiesen

*NERVA:* Die neun Stufen reichen aus und lassen sich ohne Zusatzinformation nicht weiter zusammenlegen.

**KM-487 · LAW · Kriterium für unabhängige Grenzen**

> Eine Tabelle lässt sich genau dann als Summe eines Anfangs- und eines Endwerts schreiben, wenn alle gemischten Differenzen zu einem fest gewählten Eckpunkt verschwinden.

*Lean:* `Research.BindingReader.additive_iff` · *Geltung:* Rationale Bewertungen auf einem vollständigen Produkt von möglichen Anfängen und Enden. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Interaktion zwischen den beiden Wortpositionen lässt sich ohne Kenntnis der Encodergewichte prüfen.

**KM-488 · IMP · Fehlergrenze additiver Leser**

> Der Betrag jeder gemischten Differenz beträgt höchstens das Vierfache des maximalen Fehlers einer additiven Annäherung.

*Lean:* `Research.BindingReader.uniform_error` · *Geltung:* Rationale Tabelle, gleichmäßige Fehlerschranke auf allen betrachteten Paaren. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Große gemischte Differenzen belegen, dass eine additive Darstellung die Werte nur mit entsprechendem Fehler übernehmen kann.

**KM-489 · IMP · Feste Reihenfolge möglicher Anfänge**

> Ist ein Anfang für ein Ende strikt besser, bleibt er es für alle gemeinsam zulässigen Enden im additiven Modell.

*Lean:* `Research.BindingReader.no_switch` · *Geltung:* Unabhängige Randströme innerhalb desselben Fensters. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Umkehr ist ein beobachtbares Unterscheidungsmerkmal der Ausleseregeln.

**KM-490 · LAW · Bereich eines bedingten Anfangswechsels**

> Bei zwei aufeinanderfolgenden Anfängen und zwei anschließenden Enden ergibt sich ein strikter Wechsel genau in einem offenen Intervall für die Differenz der Anfangsströme.

*Lean:* `Research.BindingReader.switch_iff` · *Geltung:* Ein Kanal mit entgegengesetzten Antrieben und Endgewichten und konstanter rationaler Erhaltung pro Schritt. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Verstärkung und die Dauer der Erinnerung bestimmen den Bereich zulässiger Grundströme.

**KM-491 · IMP · Gelöschte Anfangserinnerung**

> Bei vollständigem Löschen zwischen den Wörtern ist der strikte Wechsel in der betrachteten Anordnung unmöglich.

*Lean:* `Research.BindingReader.erased` · *Geltung:* Gleiche Anordnung mit Erhaltungsfaktor null. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-490 · *Status:* bewiesen

*NERVA:* Ein Test mit sofortiger Löschung trennt Bindung über die Zeit von der Bewertung einzelner Wörter.

**KM-492 · SUF · Eine erhaltene Spur reicht für einen Wechsel**

> Bei gleichen Grundströmen der Anfänge und positiver Verstärkung genügt jeder positive Erhaltungsfaktor für einen strikten Wechsel.

*Lean:* `Research.BindingReader.positive_memory` · *Geltung:* Exakte rationale Bewertung des einzelnen Kanals vor Rundung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-490 · *Status:* bewiesen

*NERVA:* Ein einzelner Kanal kann eine abhängige Wahl darstellen. Die Aussage garantiert keine gelernte Nutzung.

**KM-493 · SUF · Beidseitige Schranke der zeitlichen Verbindung**

> Der Betrag der Verbindung ist durch die kleinere der beiden absoluten Signalmassen multipliziert mit dem größten zulässigen Betrag pro Kanal beschränkt.

*Lean:* `Research.BindingReader.bounded` · *Geltung:* Sechzehn ganzzahlige Eingänge, nicht wachsende Spuren und begrenzte Endgewichte. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die obere Schranke liegt vor dem Auslesen der verzögerten Zustände fest.

**KM-494 · SUF · Sicheres Auslassen eines Kandidaten**

> Unterschreitet die obere Schranke aus Grundströmen und Signalmassen den zweiten bereits erreichten Wert strikt, bleibt auch die tatsächliche Bewertung darunter.

*Lean:* `Research.BindingReader.skip` · *Geltung:* Nicht wachsende Spuren, begrenzte Antriebe und Gewichte, bereits bewertete Konkurrenz. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-493 · *Status:* bewiesen

*NERVA:* Eine langsame Zustandsauswertung kann entfallen, ohne den ersten oder zweiten Rang zu verändern.

**KM-495 · LAW · Maximaler Beitrag der sechzehn Kanäle**

> Der Betrag des gemeinsamen Beitrags ist höchstens vier skalierte Einheiten.

*Lean:* `Research.BindingReader.capacity` · *Geltung:* Normierung mit dem Vierfachen des Quadrats der Kanaleinheit und den vorgegebenen Betragsgrenzen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-493 · *Status:* bewiesen

*NERVA:* Die Kopplung kann nur begrenzt gegen vorhandene Grundströme wirken.

**KM-496 · SUF · Sichere Bewertung eines Antwortpaars**

> Für Grundströme bis zu je 1024 und einen Zusatzstrom bis vier Einheiten beträgt der Gesamtbetrag höchstens 2052 Einheiten.

*Lean:* `Research.BindingReader.safe_score` · *Geltung:* Ganzzahlige skalierte Randströme mit beiden Vorzeichen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke gilt auch für die leere Vergleichsalternative.

**KM-497 · SUF · Darstellbarer Abstand zweier Zitate**

> Die Differenz zweier beschränkter Paarwerte passt betragsmäßig in eine vorzeichenbehaftete 64-Bit-Zahl.

*Lean:* `Research.BindingReader.safe_gap` · *Geltung:* Paarwerte bis 2052 Einheiten, Darstellung mit 42 Nachkommabits. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Abstandsberechnung hat genügend Reserve.

**KM-498 · SUF · Stabile Wahl zwischen Fenstern**

> Übersteigt der Vorsprung zweier um ihre Leerwerte bereinigter Kandidaten sechzehn Einheiten, bleibt die Reihenfolge auch nach vier begrenzten Zusatzströmen erhalten.

*Lean:* `Research.BindingReader.across_windows` · *Geltung:* Rohwerte bis 2052 und Zusatzströme bis vier Einheiten für jedes der beiden Zitate und beide Leerwerte. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Prüfung berücksichtigt, dass auch das jeweilige leere Vergleichsangebot einen Zusatzstrom erhält.

**KM-499 · LAW · Entscheidung durch den stärksten Konkurrenten**

> Eine Quelle schlägt alle anderen um strikt mehr als die Schwelle genau dann, wenn ihr Vorsprung gegenüber dem stärksten Konkurrenten genügt.

*Lean:* `Research.BindingReader.passes_iff` · *Geltung:* Ganzzahlige Quellenwerte mit ausgewiesenem Spitzenwert unter den Alternativen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Für die Entscheidung reichen die zwei führenden Quellen.

**KM-500 · SUF · Höchstens eine freigegebene Antwort**

> Bei einer nichtnegativen Schwelle können keine zwei Quellen zugleich allen Konkurrenten um strikt mehr als die Schwelle überlegen sein.

*Lean:* `Research.BindingReader.exclusive` · *Geltung:* Beliebige Indexmenge, ganzzahlige Quellenwerte und strikte Prüfung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch bei Gleichstand ist die Auswahl eindeutig oder leer.

**KM-501 · LAW · Gemeinsame Verschiebung der Quellenwerte**

> Die Abstandsregel ist invariant unter einer beliebigen gemeinsamen additiven Verschiebung.

*Lean:* `Research.BindingReader.common_shift` · *Geltung:* Alle Quellen zur selben Frage erhalten denselben Zuschlag. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Verschiebung aller Antworten einer Frage kann den relativen Vergleich nicht beeinflussen.

**KM-502 · SUF · Stabile Freigabe trotz Störung**

> Ein Vorsprung über der Schwelle plus dem doppelten Fehlerbudget bleibt nach jeder zugelassenen Störung ausreichend.

*Lean:* `Research.BindingReader.resistant` · *Geltung:* Ganzzahlige Quellenwerte und eine gemeinsame absolute Fehlerschranke je Quelle. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Dieser Abstand genügt für eine robuste Freigabe gegenüber allen Konkurrenten.

**KM-503 · LAW · Neue Antwort nach Quellenentzug**

> Die Entfernung einer Quelle gibt genau dann eine vorher blockierte Antwort frei, wenn der verbleibende Vorsprung die Schwelle übersteigt und die entfernte Quelle höchstens um diese Schwelle vom verbleibenden Spitzenwert abwich.

*Lean:* `Research.BindingReader.release_iff` · *Geltung:* Ganzzahlige Werte einer entfernten Quelle und der beiden stärksten übrigen Quellen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die gemessenen Fälle lassen sich anhand dreier Werte unabhängig kontrollieren.

**KM-504 · SUF · Erhalt einer absoluten Ablehnung**

> Wenn das Maximum aller Quellen die absolute Schwelle nicht übersteigt, gilt dies nach dem Entfernen einer Quelle weiterhin.

*Lean:* `Research.BindingReader.absolute_deletion` · *Geltung:* Die Bewertungen aller verbleibenden Quellen bleiben unverändert. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine freigegebene Antwort nach Entfernen einer Quelle wäre eine Verletzung dieser Eigenschaft.

**KM-505 · IMP · Konflikt zwischen Gleichstand und Entzug**

> Wer jeden Gleichstand an der Spitze einer Vierergruppe ablehnt und bei jeder Entfernung die Ablehnung beibehält, muss auch jede geordnete Dreiergruppe ablehnen.

*Lean:* `Research.BindingReader.tie_obstruction` · *Geltung:* Regeln auf ganzzahligen Werten. Jedem geordneten Tripel kann sein Spitzenwert nochmals vorangestellt werden. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein nützlicher relativer Vergleich muss für manche Eingaben eine neue Antwort nach Quellenentzug zulassen.

**KM-506 · LAW · Schwelle der nachwirkenden Hemmung**

> Eine Zelle mit Schwelle eins und Anfrageimpuls 1,5 feuert bei vorangegangener Ablehnung genau dann auf eine neue Anfrage, wenn die verbleibende Hemmung höchstens 0,5 beträgt.

*Lean:* `Research.BindingReader.inhibition_cutoff` · *Geltung:* Zwei binäre Entscheidungen, nichtnegative rationale Resthemmung nur nach Ablehnung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Berechnung trennt den Einsatz der Hemmung vom späteren Schwellenvergleich.

**KM-507 · NEC · Zwei unterscheidbare Vorgeschichten**

> Jede exakte Realisierung der Ausgaberegel bei Resthemmung über 0,5 muss die beiden vorherigen Entscheidungen in verschiedenen Zuständen speichern.

*Lean:* `Research.BindingReader.history_separation` · *Geltung:* Deterministische Ausgabe aus gespeichertem Zustand und neuer binärer Anfrage. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei identischer neuer Anfrage reicht der sichtbare Eingang allein nicht aus.

**KM-508 · LAW · Zulässige Anregung unter Störung**

> Bei Schwelle eins, Fehlerbudget ε und Resthemmung r trennt die Anregung beide Vorgeschichten unter jeder Störung genau im Intervall von 1 + ε einschließlich bis 1 + r − ε ausschließlich.

*Lean:* `Research.BindingReader.gain_interval` · *Geltung:* Aktive zweite Anfrage, additive rationale Störung mit Betrag höchstens ε. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der rechte Rand ist offen, weil die Zelle bereits bei Erreichen der Schwelle feuert.

**KM-509 · LAW · Existenz einer störfesten Trennung**

> Eine einheitliche Anregung trennt beide Vorgeschichten für jede zulässige Störung genau dann, wenn die Resthemmung größer als das Doppelte des Fehlerbudgets ist.

*Lean:* `Research.BindingReader.robust_history_iff` · *Geltung:* Nichtnegatives Fehlerbudget und rationale Eingänge am Vergleichszeitpunkt. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Damit folgt eine Grenze für die verlässliche Verwendung des kurzfristigen Zustands.

**KM-510 · LAW · Abfall bei ausbleibenden Impulsen**

> Nach n stillen Schritten bleibt von der Spur der Anteil r hoch n übrig.

*Lean:* `Research.AnswerMemory.silence` · *Geltung:* Endliche binäre Folge, rationale Rate und keine Rundung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Verzögerung ist eine messbare Manipulation.

**KM-511 · LAW · Einzelimpuls nach einer Pause**

> Der Spurwert eines einzigen früheren Impulses beträgt nach n leeren Schritten r hoch n.

*Lean:* `Research.AnswerMemory.isolated` · *Geltung:* Anfangswert null und Impulshöhe eins. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das ergibt den Abstand zum leeren Verlauf.

**KM-512 · LAW · Leseschwelle für ein verzögertes Ereignis**

> Robustes Ablesen eines isolierten Impulses gegenüber Stille verlangt genau ε < k ≤ r hoch n − ε.

*Lean:* `Research.AnswerMemory.delayed_iff` · *Geltung:* Rationale Schwelle k und nichtnegativer beidseitiger Lesefehler ε. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Schwellenbereich lässt sich vor der Messung prüfen.

**KM-513 · LAW · Mindestabstand zweier Zustände**

> Es gibt genau dann eine robuste Schwelle, wenn der verzögerte Wert größer als das doppelte Fehlerbudget ist.

*Lean:* `Research.AnswerMemory.delayed_possible` · *Geltung:* Ein isoliertes Ereignis gegenüber Stille, rationales Modell. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Grenze gilt für frei wählbare Leseschwellen.

**KM-514 · IMP · Gleiche Messung trotz verschiedener Geschichte**

> Bei einem Abstand bis zum Doppelten des Fehlerbudgets kann kein deterministischer Leser alle zulässigen Messungen korrekt zuordnen.

*Lean:* `Research.AnswerMemory.overlap` · *Geltung:* Nichtnegative Rate und additive rationale Störung am Messzeitpunkt. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Breitere nachgeschaltete Netze können die Mehrdeutigkeit am gemeinsamen Messwert nicht beseitigen.

**KM-515 · SUF · Letztes Ereignis mit beliebiger Vorgeschichte**

> Die Rate 1/4 und die Schwelle 2/3 unterscheiden den letzten Impuls bei Lesefehler bis 1/32.

*Lean:* `Research.AnswerMemory.rapid` · *Geltung:* Jede endliche binäre Vorgeschichte und exakte Spurentwicklung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine kurze Spur kann die vorige Wortentscheidung abgrenzen.

**KM-516 · NEC · Interferenz durch zwei alte Impulse**

> Jede robuste Schwelle für das jüngste Ereignis erfordert r + r² + 2ε < 1.

*Lean:* `Research.AnswerMemory.recent_limit` · *Geltung:* Nichtnegatives Fehlerbudget und beliebige endliche Vorgeschichte. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwei frühere Impulse können eine zu langsame Spur überlasten.

**KM-517 · IMP · Eine Rate für zwei Leseaufgaben**

> Keine nichtnegative Rate erlaubt gleichzeitig robuste Schwellen für das jüngste Ereignis und für einen isolierten Impuls nach acht leeren Schritten.

*Lean:* `Research.AnswerMemory.one_insufficient` · *Geltung:* Eine Spur, zwei Schwellen und maximal 1/32 additiver Fehler beim Lesen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Grenze betrifft eine bestimmte Form der Zustandsauslese.

**KM-518 · SUF · Zwei Raten für zwei Leseaufgaben**

> Mit Rate 1/4 und einer zweiten Rate ab 15/16 gelingen beide Prüfungen an Schwellen 2/3 und 1/2.

*Lean:* `Research.AnswerMemory.two_sufficient` · *Geltung:* Einheitsimpulse, acht leere Schritte und rationaler Lesefehler bis 1/32. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Dies begründet einen gezielten Vergleich zweier Zeitkonstanten.

**KM-519 · LAW · Gleichheit nach der Kodierung**

> Aus E(x) = E(y) folgt F(E(x)) = F(E(y)) für jede Funktion F.

*Lean:* `Research.CapabilityLab.same_input` · *Geltung:* Beliebige deterministische Verarbeitung bei gleichem Zustand. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehr nachgelagerte Zellen lösen keine Kollision des Eingangscodes.

**KM-520 · LAW · Gleicher Verlauf bei gleichem Anfangszustand**

> Gleiche kodierte Beobachtungsfolgen erzeugen bei identischem Start dieselbe Ausgabe.

*Lean:* `Research.CapabilityLab.same_history` · *Geltung:* Deterministischer Schritt mit beliebigem Zustand einschließlich der Gewichte. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Argument umfasst Lernprozesse und Gedächtnis.

**KM-521 · NEC · Unterscheidbare Folgen für verschiedene Ziele**

> Zwei korrekt erzeugte unterschiedliche Antworten erfordern unterscheidbare kodierte Eingangsfolgen.

*Lean:* `Research.CapabilityLab.separated_or_wrong` · *Geltung:* Identischer Start und dieselbe deterministische Auslese. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine frühere Beobachtung kann die zur Trennung nötige Information liefern.

**KM-522 · LAW · Darstellbarkeit über einen Sensorcode**

> Ein deterministischer Leser existiert genau dann, wenn das Ziel für alle Reize mit gleichem Code gleich ist.

*Lean:* `Research.CapabilityLab.factorization` · *Geltung:* Beliebige Funktionen und nichtleere Ausgabemenge, keine Lernbeschränkung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Bedingung trennt Informationsverlust von mangelnder Lernbarkeit.

**KM-523 · LAW · Exakte Trefferzahl bei ununterscheidbaren Paaren**

> Bei jeweils gleicher Entscheidung für zwei gegensätzliche binäre Ziele gibt es insgesamt genau einen Treffer pro Paar.

*Lean:* `Research.CapabilityLab.paired_total` · *Geltung:* Endliche Menge solcher Paare mit je einer binären Ausgabe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Ausfallkontrolle hat eine feste Trefferquote von 50 Prozent.

**KM-524 · IMP · Grenze getrennter Merkmalsbeiträge**

> Eine Summe zweier beliebiger Einzelbeiträge erreicht auf vier Schachbrettfeldern höchstens drei Treffer.

*Lean:* `Research.CapabilityLab.additive_bound` · *Geltung:* Zwei Werte je Reizkomponente, rationale Summen und Entscheidung eins genau bei positivem Abstand. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beliebige Breite der beiden getrennten Teilnetze ändert die Schranke nicht.

**KM-525 · SUF · Drei Schachbrettfelder sind erreichbar**

> Die additiven Abstände 1, 0, 0 und −1 erzielen auf dem diagonal positiven Quadrat genau drei Treffer.

*Lean:* `Research.CapabilityLab.tight` · *Geltung:* Bei Gleichstand gewinnt Ausgang null. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Obergrenze ist für die einzelne Vierergruppe erreichbar.

**KM-526 · SUF · Getrennter Wert für jede Kombination**

> Ein eigener Beitrag für jede Kombination zweier Bits reicht zur Darstellung jeder binären Zuordnung.

*Lean:* `Research.CapabilityLab.lookup` · *Geltung:* Vier kombinierte Adressen, freie Wahl der Vorzeichen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Existenz einer Lösung lässt ihre Entstehung aus einer lokalen Regel offen.

**KM-546 · IMP · Der TAM-Start widerlegt die Umkehrung**

> G1 gilt mit der Erwerbsmarge, starkes G1 scheitert am Start.

*Lean:* `Research.Integration.weak_only` · *Geltung:* Alle gültigen TAM-Parameter. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-540, KM-060 · *Status:* bewiesen

*NERVA:* Eine Einübungsphase ist hier unverzichtbar.

**KM-547 · IMP · Statische Trennung ohne Gedächtnis**

> Ein festes Reizmerkmal trennt immer mit Abstand eins, obwohl kein Gedächtniswert wechselt.

*Lean:* `Research.Integration.strong_without_memory` · *Geltung:* Binäre Reize, ein Zustand. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* KM-540, KM-012 · *Status:* bewiesen

*NERVA:* Zuverlässigkeit allein belegt keinen Erwerb.

**KM-553 · IMP · Unvereinbare Lerngeschichten**

> Zwei einzeln dauerhaft erreichbare Ziele haben keinen gemeinsamen Prüfzeitpunkt.

*Lean:* `Research.Integration.separate_not_joint` · *Geltung:* Der erste Reiz entscheidet unwiderruflich. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-548 · *Status:* bewiesen

*NERVA:* Zeigt die Bedeutung der beliebigen Vorgeschichte.

**KM-556 · LAW · Einheitlicher Gewichtsverlust im Leerlauf**

> Eine feste Zahl leerer Schritte setzt nach jeder gemischten Vorgeschichte alle Gedächtniswerte auf null.

*Lean:* `Research.Tam.idle_reset` · *Geltung:* Gültiges TAM mit positiver Depressionsschwelle. Die Spuren dürfen noch positiv sein. · *Annahmen:* A1 zulässige Parameter, A9 positive Depressionsschwelle, A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-063, KM-077, KM-577 · *Status:* bewiesen

*NERVA:* Die Pausenlänge hängt nur von den Parametern ab.

**KM-557 · IMP · Kein persistenter TAM-Kanal**

> Bei positiver Schwelle scheitert G2 für jede Marge und jede Erwerbsfolge.

*Lean:* `Research.Tam.positive_threshold_no_G2` · *Geltung:* Leerlauf ist als Fortsetzung zulässig. · *Annahmen:* A1 zulässige Parameter, A9 positive Depressionsschwelle, A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-556 · *Status:* bewiesen

*NERVA:* Erweitert den bisherigen Befund für Kanal A.

**KM-558 · LAW · Reine Verstärkung bei Schwelle null**

> Kein erreichbarer Gewichtsschritt senkt einen Speicherwert.

*Lean:* `Research.Tam.zero_threshold_monotone` · *Geltung:* Gültiges TAM mit Schwelle null. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G2 Gedächtnis, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-061, KM-063 · *Status:* bewiesen

*NERVA:* Ein stabilisierter Betrag begrenzt die Revision.

**KM-559 · LAW · Gemeinsamer dauerhafter TAM-Erwerb**

> Beide Kanäle erreichen dauerhaft die Erwerbsschwelle genau bei Depressionsschwelle null.

*Lean:* `Research.Tam.joint_iff_zero` · *Geltung:* Alle gültigen Parameter, beide Reize und beliebige Fortsetzungen. · *Annahmen:* A1 zulässige Parameter, A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-550, KM-556, KM-558 · *Status:* bewiesen

*NERVA:* Grenzt den zweistufigen Meilenstein gegen dauerhaften Erwerb ab.

**KM-560 · LAW · Genaue Grenze für G5**

> Eine positive G5-Marge existiert genau bei Depressionsschwelle null.

*Lean:* `Research.Tam.G5_iff_zero` · *Geltung:* Gültiges TAM einschließlich Leerlauf. · *Annahmen:* A1 zulässige Parameter, A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-035, KM-557, KM-558 · *Status:* bewiesen

*NERVA:* Liefert eine vollständige Parameterentscheidung über G5.

**KM-561 · IMP · G5 und G9 im TAM unvereinbar**

> Kein gültiger fester Parametersatz erfüllt beide Ziele.

*Lean:* `Research.Tam.no_G5_and_G9` · *Geltung:* Beliebiges G9-Protokoll, auch verschiedene Margen. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-554, KM-558, KM-560 · *Status:* bewiesen

*NERVA:* Die Wahl einer anderen festen Schwelle allein reicht hier nicht.

**KM-562 · LAW · Revision nach drei Vorschlägen**

> Drei identische Vorschläge erreichen den vorgeschlagenen Wert exakt.

*Lean:* `Research.Cognitive.three_confirmations` · *Geltung:* Rationale lokale Regel, Historie von −3 bis 3. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-420 · *Status:* bewiesen

*NERVA:* Eine endliche Schutzdauer erlaubt vollständige Revision.

**KM-563 · LAW · Vorzeichenwechsel nach Schutz**

> Bei Startwert eins und Historie drei lauten die Werte nach Gegenimpulsen 1/2, 1/8 und −1.

*Lean:* `Research.Cognitive.protected_reversal` · *Geltung:* Konstanter Vorschlag −1. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-421, KM-562 · *Status:* bewiesen

*NERVA:* Die beiden ersten Gegenimpulse lassen das Vorzeichen intakt.

**KM-564 · SUF · Beide Kontakte bleiben revidierbar**

> Nach einem gemeinsamen Präfix bleiben beide Beträge mindestens 1/8. Drei gleiche Vorschläge ändern gezielt einen Kontakt auf den gewünschten Wert.

*Lean:* `Research.Cognitive.Pair.joint_revision` · *Geltung:* Getrennte Kontakte, Vorschläge ±1 oder Pause. Auch der Schutzstatus des anderen bleibt gleich. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-550, KM-562 · *Status:* bewiesen

*NERVA:* Erhält die Korrekturfähigkeit bei beliebiger weiterer Erfahrung.

**KM-565 · SUF · G5 am Kontaktpaar**

> Das Kontaktpaar erfüllt G5 mit Marge 1/8.

*Lean:* `Research.Cognitive.Pair.continual` · *Geltung:* Betragsabstand zum Startwert null. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-015, KM-564 · *Status:* bewiesen

*NERVA:* Ein Vorzeichenwechsel ist mit dieser Form von G5 verträglich.

**KM-566 · SUF · G9 am Kontaktpaar**

> Bei allen Änderungen des zweiten Kontakts bleibt der erste bei eins. Drei Bestätigungen stellen den zweiten ein.

*Lean:* `Research.Cognitive.Pair.revisable` · *Geltung:* Marge eins, getrennte lokale Eingänge und beliebige Haltezeiten. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-528, KM-562 · *Status:* bewiesen

*NERVA:* Dasselbe Modell erlaubt Neuaufnahme und Korrektur.

**KM-569 · SUF · Adressierter Referenzspeicher**

> Eine Bank mit k Plätzen erfüllt G8 für jedes positive k.

*Lean:* `Research.Cognitive.Bank.selective` · *Geltung:* Direkte Adressierung und expliziter Abrufreiz. · *Annahmen:* — · *Ziele:* G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* KM-527 · *Status:* bewiesen

*NERVA:* Eine Vergleichsarchitektur für die benötigte Steuerung.

**KM-578 · SUF · Projektionen aus drei Kombinationen**

> Drei belegte Ecken schalten zwei feste Leser frei. Die vierte Kombination wird mit beiden Merkmalen richtig repräsentiert.

*Lean:* `Research.Cognitive.Facets.learned_grid` · *Geltung:* Binäre getrennte Eingangsachsen und monotone lokale Belegung. · *Annahmen:* — · *Ziele:* G10 Hierarchische Repräsentationen, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* KM-530 · *Status:* bewiesen

*NERVA:* Der Erwerb der sensorischen Zerlegung bleibt offen.

**KM-580 · SUF · Zwei Eingriffe genügen**

> Die Setzungen null und eins sowie ein Ungleichheitsbit trennen beide Welten.

*Lean:* `Research.Causal.two_actions` · *Geltung:* Die Wirkung wird jeweils beobachtet. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* KM-531, KM-579 · *Status:* bewiesen

*NERVA:* Zeigt die Schärfe für feste Pläne.

**KM-581 · IMP · Kausaltest ohne exakte G4-Prognose**

> Der Detektor erfüllt G12 und verfehlt G4 bei Fehler null und Marge eins.

*Lean:* `Research.Integration.causal_without_prediction` · *Geltung:* Binärer Interventionstest mit festem Messwert. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G12 Kausaler Wissenserwerb · *Hängt ab von:* KM-580 · *Status:* bewiesen

*NERVA:* Diese Form der Vorhersage ist für den Test entbehrlich.

**KM-583 · SUF · Vorrang bei sinkender Abweichung**

> Die positive Abnahme lokaler Fensterwerte erfüllt G14.

*Lean:* `Research.Exploration.progress_selects` · *Geltung:* Vorgegebene Fensterwerte ohne Schätzfehler. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* KM-533 · *Status:* bewiesen

*NERVA:* Ein Kontrollbeispiel für das interne Signal.

**KM-584 · IMP · Falle der reinen Neuheit**

> Bei beliebig vielen Wiederholungen gewinnt immer die Quelle mit hoher konstanter Abweichung.

*Lean:* `Research.Exploration.novelty_trap` · *Geltung:* Fenster (0,0), (2,1) und (3,3), maximaler aktueller Wert gewinnt. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* KM-533 · *Status:* bewiesen

*NERVA:* Der Gewinner erzielt keinen Fortschritt.

**KM-585 · LAW · Rauschpfad mit wechselndem Symbol**

> Jeder Pfad ohne Selbstübergang bei Sprungstärke zwei dominiert den Einheitswechsel des Zweiertakts.

*Lean:* `Research.Exploration.noise_dominates` · *Geltung:* Drei Symbole, die Wahl zwischen beiden Nachfolgern darf zufällig sein. · *Annahmen:* — · *Ziele:* G14 Intrinsische Exploration · *Hängt ab von:* KM-584 · *Status:* bewiesen

*NERVA:* Die Sprungstärke allein kann den Vorrang festlegen.

**KM-588 · IMP · Zwei Aktionen ohne G8**

> Ein endlicher Automat erfüllt G16, aber kein G8.

*Lean:* `Research.Integration.Script.two_steps_without_G8` · *Geltung:* Zwei feste Routen, binäre Ausgabe ohne Leerwert. · *Annahmen:* — · *Ziele:* G8 Selektives Arbeitsgedächtnis, G16 Mehrstufige Handlungsplanung · *Hängt ab von:* KM-527, KM-535 · *Status:* bewiesen

*NERVA:* Ein fertiger Ablaufplan setzt keine frei adressierbaren Plätze voraus.

**KM-591 · IMP · Exakte Superposition ohne XOR**

> Ein Leser erfüllt G7 mit Fehler null und scheitert für dieselben Teile am XOR-Test.

*Lean:* `Research.Scaling.SumReader.sum_without_xor` · *Geltung:* Zwei unabhängig beschreibbare Einträge und feste Paarproben. · *Annahmen:* — · *Ziele:* G7 Rekombination, G17 Logische Rekombination · *Hängt ab von:* KM-017, KM-590 · *Status:* bewiesen

*NERVA:* Begrenzt die logische Aussagekraft von G7.

**KM-596 · IMP · Gedächtnis ohne Reiztrennung**

> Ein dauerhaft gesetztes Bit erfüllt G2, obwohl die Antwort konstant ist.

*Lean:* `Research.Integration.memory_without_separation` · *Geltung:* Binäre Eingaben und Marge eins. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* KM-011, KM-012 · *Status:* bewiesen

*NERVA:* Widerlegt eine frühere Kante im Zielgraphen.

**KM-597 · IMP · Assoziation ohne Persistenz**

> Ein Speicher des letzten Reizes erfüllt G3 mit Marge eins und kein G2.

*Lean:* `Research.Integration.association_without_persistence` · *Geltung:* Ein Leerreiz löscht beide Kanäle. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* KM-038 · *Status:* bewiesen

*NERVA:* Präzisiert die Grenze der existenziellen Änderung.

**KM-607 · LAW · Exakte Grenze beim regelmäßigen Auffrischen**

> Beim strikten Wechsel A, B, A, B, … erreichen beide Gewichte ab dem zweiten Reiz durchgehend mindestens die Erwerbsmarge genau dann, wenn θ ≤ ρ · peak.

*Lean:* `Research.Tam.rehearsal_iff` · *Geltung:* Gültiges TAM ab dem leeren Anfangszustand. Jeder Schritt ab dem ersten Paar wird geprüft. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-066, KM-067 · *Status:* bewiesen

*NERVA:* Ein fester Wiederholungsplan kann bei positiver Schwelle die Gewichte erhalten. Eine hinreichend lange Pause löscht sie dennoch.

**KM-610 · NEC · Informationsgrenze bei Rückfragen**

> Bei n gegensätzlich bewerteten Paaren sind höchstens n plus die Zahl der Paare mit verschiedenen Beobachtungen richtig.

*Lean:* `Research.Corroboration.information_budget` · *Geltung:* Endliche Paare, deterministische binäre Antworten, dieselbe Auswertung je Paar. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-521 · *Status:* bewiesen

*NERVA:* Die geänderte Beobachtung bestimmt den maximalen Zusatznutzen einer Rückfrage.

**KM-611 · SUF · Erreichbarkeit der Informationsgrenze**

> Bei frei adressierbaren Paaren erreicht eine passende Tabelle die Grenze auf jedem Paar zugleich.

*Lean:* `Research.Corroboration.table_tight` · *Geltung:* Die Auswertung kennt den Paarindex und die zuzuordnenden Zielwerte. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-610 · *Status:* bewiesen

*NERVA:* Die Existenz einer Tabelle lässt offen, wie sie zu lernen ist.

**KM-612 · LAW · Bekannte Herkunft bleibt einmal gezählt**

> Ein weiterer Eintrag eines bereits enthaltenen Werts ändert die Ausgabe auf einer Menge nicht.

*Lean:* `Research.Corroboration.duplicate` · *Geltung:* Gleiche Herkunft und gleicher Inhalt sind als identischer Eintrag kodiert. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das schützt gegen bekannte Wiederholungen im selben Fenster. Kopien mit anderem Namen bleiben offen.

**KM-613 · LAW · Normierung zweier zeitlicher Richtungen**

> Die gegensätzlichen Kontaktstärken w(a,b) und w(b,a) mit je einer Pseudozählung summieren sich zu eins.

*Lean:* `Research.Corroboration.normalized` · *Geltung:* Natürliche Kontaktzählungen und rationale Gewichte. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwei gegensätzliche Ausgänge können die Evidenz eines Kanals tragen.

**KM-614 · LAW · Schrittweite der lokalen Bestätigung**

> Die Verstärkung bei einer weiteren positiven Beobachtung ist der Rest bis eins geteilt durch a+b+3.

*Lean:* `Research.Corroboration.positive_step` · *Geltung:* Kontakt mit a positiven und b negativen Beobachtungen, exakte Rechnung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-613 · *Status:* bewiesen

*NERVA:* Mit der Zahl der Erlebnisse sinkt die Änderbarkeit.

**KM-615 · LAW · Schwelle für eine spätere Korrektur**

> Nach k weiteren positiven Beobachtungen gewinnt die positive Richtung genau bei a+k>b.

*Lean:* `Research.Corroboration.inertia` · *Geltung:* Zwei Kontaktzählungen ohne Zeitverlust und ohne Rücksetzung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-613 · *Status:* bewiesen

*NERVA:* Die Schwelle wächst mit dem Vorsprung früherer gegenteiliger Erlebnisse.

**KM-616 · SUF · Drei Gegenimpulse genügen im Zählmodell**

> Nach drei aufeinanderfolgenden Vorschlägen in dieselbe Richtung ist deren Gewicht größer als das der Gegenrichtung.

*Lean:* `Research.Corroboration.third_switch` · *Geltung:* Bei mindestens zwei vorangegangenen gleichen Vorschlägen und gegnerischem Vorsprung setzt der nächste Schritt die Zähler auf drei und null. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* KM-615 · *Status:* bewiesen

*NERVA:* Die Wirkung ist lokal. Drei Impulse können dieselbe falsche Meldung wiederholen.

**KM-617 · LAW · Symmetrie durch invertierte Wiederholung**

> Nach jeder ursprünglichen und invertierten Darbietung ergänzen sich die Gewichte der beiden Meldungsrichtungen zu eins.

*Lean:* `Research.Corroboration.reflected` · *Geltung:* Beliebige vier Anzahlen einer binären Kreuztabelle, beide Bits werden gemeinsam umgekehrt, reine Zählregel. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-613 · *Status:* bewiesen

*NERVA:* Die künstliche Wiederholung setzt eine bestimmte Form der Symmetrie durch.

**KM-618 · IMP · Inversion kann eine bevorzugte Zuordnung zerstören**

> Bei den Häufigkeiten (2,1) und (7,0) wird aus zwei positiven Präferenzen nach der Spiegelung eine negative Präferenz für den ersten Eingang.

*Lean:* `Research.Corroboration.asymmetry_cost` · *Geltung:* Zwei binäre Meldungen mit asymmetrischen Häufigkeiten. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-617 · *Status:* bewiesen

*NERVA:* Eine invertierte Darbietung ist nicht allgemein zieltreu.

**KM-619 · LAW · Grenze zweier symmetrischer Beobachter**

> Für jede binäre Entscheidung aus zwei Berichten übersteigt der Erwartungswert nicht die Trefferrate des zuverlässigeren Kanals.

*Lean:* `Research.Corroboration.best_pair` · *Geltung:* Gleich wahrscheinliche Ziele und bedingt unabhängige symmetrische Fehler, 1/2 ≤ q ≤ p ≤ 1. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine zweite Beobachtung allein muss die binäre Trefferquote nicht erhöhen.

**KM-620 · SUF · Dritte Stimme nur bei Widerspruch**

> Nur bei unterschiedlichen ersten Stimmen die dritte Stimme zu lesen liefert immer die Dreiermehrheit.

*Lean:* `Research.Corroboration.consult_majority` · *Geltung:* Drei binäre Stimmen, unabhängig von deren Herkunft und Verteilung. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die zusätzliche Beobachtung kann von einem lokalen Widerspruchssignal abhängen.

**KM-621 · LAW · Erwartete Kosten der dritten Abfrage**

> Für zwei unabhängige symmetrische Beobachter mit mindestens halber Trefferrate liegt die erwartete Zahl der Antworten bis zur Dreiermehrheit bei höchstens 5/2.

*Lean:* `Research.Corroboration.saves_half` · *Geltung:* Die Wahrscheinlichkeit einer Abweichung ist p(1−q)+(1−p)q. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-620 · *Status:* bewiesen

*NERVA:* Die geschlossene Auswertung verlangt im Mittel weniger als drei Rückmeldungen.

**KM-622 · LAW · Wann sich ein dritter Beobachter lohnt**

> Die Mehrheit übertrifft die erste Stimme genau dann, wenn (1−p)qr größer als p(1−q)(1−r) ist.

*Lean:* `Research.Corroboration.gain_iff` · *Geltung:* Drei unabhängige Richtigkeitsereignisse mit Wahrscheinlichkeiten p, q und r. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-619, KM-620 · *Status:* bewiesen

*NERVA:* Unter dieser Annahme hängt der Gewinn von Verbesserungen und Verschlechterungen im Konfliktfall ab.

**KM-623 · LAW · Grenze einer wiederholten Aussage**

> Zwei identische erste Antworten legen die Dreiermehrheit unabhängig von der letzten Stimme fest.

*Lean:* `Research.Corroboration.copy_majority` · *Geltung:* Binäre Antworten, kein Rückschluss von Übereinstimmung auf Unabhängigkeit. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-620 · *Status:* bewiesen

*NERVA:* Eine kopierte Behauptung kann die Nachfrage ausschalten.

**KM-624 · LAW · Exakte Wirkung in beliebigen endlichen Daten**

> Die Treffer nach Rückfrage plus neu entstandene Fehler entsprechen den bisherigen Treffern plus Berichtigungen.

*Lean:* `Research.Corroboration.net_batch` · *Geltung:* Endliche binäre Beobachtungsreihen, beliebige Abhängigkeit der drei Beobachter. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-620 · *Status:* bewiesen

*NERVA:* Die Identität ist auch bei korrelierten Urteilen ohne Wahrscheinlichkeitsmodell auswertbar.

**KM-625 · NEC · Anfragen begrenzen den Umfang der Änderungen**

> Die Summe aus Berichtigungen und Rückschritten übersteigt die Zahl der Widersprüche zwischen den ersten beiden Antworten nicht.

*Lean:* `Research.Corroboration.revisions_bounded` · *Geltung:* Drei binäre Beobachtungen mit dritter Abfrage nur bei Uneinigkeit. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-624 · *Status:* bewiesen

*NERVA:* Die Kosten der Rückfrage und die geänderten Entscheidungen lassen sich zusammen prüfen.

**KM-626 · NEC · Vier richtige Antworten benötigen genügend Kontrast**

> Bei abwechselnd positiven und negativen Zielen und Mindestmarge t sind höchstens drei Antworten richtig, falls die alternierende Summe der vier Messwerte kleiner als 4t ist.

*Lean:* `Research.Corroboration.four_margin` · *Geltung:* Vier rationale Messwerte. Auf der Diagonale gilt das positive Ziel. · *Annahmen:* — · *Ziele:* G7 Rekombination, G10 Hierarchische Repräsentationen · *Hängt ab von:* KM-610 · *Status:* bewiesen

*NERVA:* Auch bei Rundung der Ströme lässt sich die Bedingung an den aufgezeichneten Werten prüfen.

**KM-627 · IMP · Grenze einer additiven Auswertung**

> Zwei addierte Merkmale können ein Schachbrett von vier Zielen mit positiver Mindestmarge höchstens dreimal treffen.

*Lean:* `Research.Corroboration.additive_limit` · *Geltung:* Beliebige rationale Zeilen- und Spaltenwerte mit positiver Schwelle. · *Annahmen:* — · *Ziele:* G7 Rekombination, G10 Hierarchische Repräsentationen · *Hängt ab von:* KM-626 · *Status:* bewiesen

*NERVA:* Eine größere Zahl von Kontakten mit derselben additiven Ablesung beseitigt das Hindernis nicht.

**KM-628 · SUF · Eine eigene Adresse kann die vierte Antwort retten**

> Es gibt additive Beiträge mit drei Treffern, die mit einer einzigen abweichenden Antwort vier Treffer erreichen.

*Lean:* `Research.Corroboration.one_override` · *Geltung:* Explizites rationales Beispiel, feste Schwelle eins. Die Adresse wird vorausgesetzt. · *Annahmen:* — · *Ziele:* G7 Rekombination, G10 Hierarchische Repräsentationen · *Hängt ab von:* KM-627 · *Status:* bewiesen

*NERVA:* Eine spezialisierte Zelle kann in diesem Fall genügen. Ihr Lernerfolg bleibt zu prüfen.

**KM-629 · NEC · Treffergrenze für mehrere Vierergruppen**

> Pro Gruppe sind höchstens drei Treffer plus ein weiterer Treffer bei Beteiligung der Zusatzstufe möglich, wenn alle übrigen Gruppen die Kontrastbedingung erfüllen.

*Lean:* `Research.Corroboration.rectangle_budget` · *Geltung:* Endliche Familie, bei Überschneidungen zählen Fälle mehrfach. · *Annahmen:* — · *Ziele:* G7 Rekombination, G10 Hierarchische Repräsentationen · *Hängt ab von:* KM-626 · *Status:* bewiesen

*NERVA:* Disjunkte Gruppen liefern eine Untergrenze der unvermeidbaren Fehler bei beschränkter Belegung.

**KM-630 · LAW · Korrekturschritt am stärksten Rivalen**

> Die neue Differenz zum gewählten Rivalen ist das Maximum aus eins und der alten Differenz.

*Lean:* `Research.Allocation.own_gap` · *Geltung:* Positive Zahl aktiver Eingänge und rationale Summen. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Lernregel lässt sich für ein festes Ausgangspaar überprüfen.

**KM-631 · IMP · Ein dritter Ausgang kann gewinnen**

> Bei Anfangswerten null, vier und drei liegt das Ziel nach der Paaränderung um eins vor dem Rivalen und immer noch unter dem dritten Ausgang.

*Lean:* `Research.Allocation.third_winner` · *Geltung:* Drei Ausgangswerte, ein Eingang. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-630 · *Status:* bewiesen

*NERVA:* Eine Lektion garantiert keine richtige Mehrklassenwahl.

**KM-632 · LAW · Überlappende Eingänge**

> Bei k gemeinsamen Eingängen verschiebt ein entgegengesetzter Schritt δ die Differenz um 2kδ.

*Lean:* `Research.Allocation.interference` · *Geltung:* Konstante Änderung je gemeinsamem Eingang. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Überschneidungen erklären mögliche Nebenwirkungen auf frühere Zuordnungen.

**KM-633 · SUF · Geschützter Vorsprung**

> Übersteigt der Vorsprung die doppelte gesamte Änderung einer Seite, bleibt die paarweise Rangfolge erhalten.

*Lean:* `Research.Allocation.protected_winner` · *Geltung:* Ein festes Paar bei additiver Übertragung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-632 · *Status:* bewiesen

*NERVA:* Für mehrere Rivalen ist die Prüfung pro betroffenem Paar nötig.

**KM-634 · LAW · Gleiche Summenänderung**

> Bei gleichem Ausgangszustand liefert die mittlere Lernbereitschaft dieselbe gesamte Änderung auf dem unterrichteten Beispiel wie die individuellen Faktoren.

*Lean:* `Research.Allocation.matched_gain` · *Geltung:* Endlich viele aktive Eingänge, Anzahl ungleich null. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Kontrolle trennt die Größe vom Verteilungsmuster eines Lernschritts.

**KM-635 · LAW · Verschiedene Teiländerungen**

> Die Faktoren eins und ein Halb stimmen in der Summe mit zwei Mittelwerten überein, liegen aber einzeln darüber und darunter.

*Lean:* `Research.Allocation.redistribution` · *Geltung:* Zwei aktive Kontakte. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G6 Generalisierung · *Hängt ab von:* KM-634 · *Status:* bewiesen

*NERVA:* Eine spätere Teilaktivierung kann die beiden Regeln unterscheiden.

**KM-636 · LAW · Exakte Übereinstimmung von Eingangsmengen**

> Die doppelte Schnittgröße ist genau dann gleich der Summe der Größen, wenn beide Mengen gleich sind.

*Lean:* `Research.Allocation.full_match` · *Geltung:* Endliche Mengen, für einen Quotienten wird ein positiver Nenner vorausgesetzt. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleiche Wortmengen und Wortpaare können verschiedene ursprüngliche Texte darstellen.

**KM-637 · LAW · Abruf ohne Ausnahme**

> Bei fehlender Ausnahme bleibt die allgemeine Antwort erhalten.

*Lean:* `Research.Allocation.absent` · *Geltung:* Vorrang für einen vorhandenen exakten Eintrag. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein unbelegter Schlüssel erhält keinen Transfer aus anderen Ausnahmen.

**KM-638 · IMP · Widerspruch bei gleichem Schlüssel**

> Ein deterministischer Leser kann zwei verschiedene Ziele bei derselben Kodierung nicht beide treffen.

*Lean:* `Research.Allocation.collision` · *Geltung:* Gleiche zusätzliche Eingaben und gleicher Zustand im Leser. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine größere nachgeschaltete Stufe schafft keine fehlende Information.

**KM-639 · SUF · Aufnahme einer Korrektur**

> Nach einer unbeschränkten gezielten Aktualisierung gibt der betreffende Schlüssel den Lehrwert zurück.

*Lean:* `Research.Allocation.teach` · *Geltung:* Feste allgemeine Antwortfunktion und kein Verdrängen. · *Annahmen:* — · *Ziele:* G8 Selektives Arbeitsgedächtnis, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zielantwort ist auch nach Freigabe bei Übereinstimmung korrekt.

**KM-640 · SUF · Schutz anderer Schlüssel**

> Eine gezielte Aktualisierung lässt die Antwort an jedem anderen Schlüssel unverändert.

*Lean:* `Research.Allocation.preserve` · *Geltung:* Feste allgemeine Antwortfunktion, kein Überlauf und exakter Abruf. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Garantie endet bei Verdrängung, unscharfer Wahl oder Drift der ersten Stufe.

**KM-641 · LAW · Freigabe bei Übereinstimmung**

> Nach dem Schreiben ist der aktualisierte Schlüssel genau dann frei, wenn die Basis das Lehrziel trifft.

*Lean:* `Research.Allocation.admission` · *Geltung:* Ein exakter Schlüssel pro Ausnahme. · *Annahmen:* — · *Ziele:* G8 Selektives Arbeitsgedächtnis, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Rückkehr zur allgemeinen Regel spart einen belegten Platz.

**KM-642 · NEC · Fehlerschranke für belegte Plätze**

> Die Anzahl der Abweichungen der Basis vom Ziel ist höchstens die Zahl der Belegungen plus der verbleibenden Fehler.

*Lean:* `Research.Allocation.faults` · *Geltung:* Endliche Menge verschiedener Schlüssel, unveränderte Basis. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* KM-637 · *Status:* bewiesen

*NERVA:* Jede zusätzliche genaue Zelle kann höchstens einen weiteren abweichenden Schlüssel berichtigen.

**KM-643 · LAW · Minimale Belegung**

> Perfekter Abruf mit einem gegebenen Budget ist genau dann darstellbar, wenn die Anzahl der abweichenden Schlüssel in das Budget passt.

*Lean:* `Research.Allocation.capacity` · *Geltung:* Ein frei wählbarer Eintrag pro Schlüssel auf endlichem Gebiet. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-642 · *Status:* bewiesen

*NERVA:* Die erreichbare Endbelegung unterscheidet sich vom Platzbedarf während des Unterrichts.

**KM-644 · LAW · Maximale Belegung entlang einer Folge**

> Der rekursive Höchstwert liegt genau dann im Budget, wenn nach jedem Anfangsstück der Folge die nötige Belegung im Budget liegt.

*Lean:* `Research.Allocation.peak_iff` · *Geltung:* Endlicher Verlauf von Aufnahmen und Freigaben einschließlich des Anfangszustands. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zwischenstände innerhalb einer Phase gehen in die benötigte Reserve ein.

**KM-645 · LAW · Freigabe vor Aufnahme**

> Erst freigeben, dann neu aufnehmen benötigt die Anfangsgröße als Höchstwert. Bei vertauschter Reihenfolge ist ein Platz mehr nötig.

*Lean:* `Research.Allocation.release_first` · *Geltung:* Ein vorhandener und ein abwesender Schlüssel. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Unterrichtsreihenfolge kann Überlauf verursachen.

**KM-646 · LAW · Gleiche endgültige Ausnahmen**

> Die beiden Reihenfolgen von Aufnahme und Freigabe führen ohne Verdrängung auf dieselbe Ausnahmemenge.

*Lean:* `Research.Allocation.same_final` · *Geltung:* Ein vorhandener und ein abwesender Schlüssel. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Endmenge allein bestimmt die Belegungsspitze nicht.

**KM-647 · NEC · Fehlender Wiedererwerb**

> Ein fehlender Schlüssel bleibt nach einer Folge ohne erneute Ansprache abwesend.

*Lean:* `Research.Allocation.lost_until_relearned` · *Geltung:* Aktualisierung jeweils nur am angesprochenen Schlüssel. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein erst später frei werdender Platz stellt eine verlorene Ausnahme nicht von allein wieder her.

**KM-648 · LAW · Exaktes Budget für jeden Zeitpunkt**

> Der Belegungshöchstwert passt genau dann ins Budget, wenn für jedes Anfangsstück ein vollständig richtiges Ausnahmengedächtnis im Budget existiert.

*Lean:* `Research.Allocation.stream_budget` · *Geltung:* Konstante falsche Basis als Binärcode, alle benötigten Schlüssel innerhalb eines festen endlichen Gebiets. Die Zeugen dürfen wechseln. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* KM-643, KM-644 · *Status:* bewiesen

*NERVA:* Die Aussage beschreibt Darstellbarkeit an allen Zeitpunkten und lässt die Wahl einer Ersetzungspolitik offen.

**KM-649 · IMP · Grenze der Priorisierung**

> Bei zwei verschiedenen Schlüsseln und höchstens einem behaltenen Schlüssel fehlt mindestens einer von beiden.

*Lean:* `Research.Allocation.eviction_dilemma` · *Geltung:* Ein einziger verfügbarer Platz. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Häufigkeit gibt keine Garantie für jede mögliche nächste Anfrage.

**KM-650 · LAW · Binäre Diagnose der Wissenslücke**

> Im binären Prüfmodell gilt G19 genau dann, wenn der frühe Meldekanal für jeden Reiz mit dem Fehlerbit übereinstimmt.

*Lean:* `Research.Clarification.exact_flag` · *Geltung:* Fehler null oder eins, beide Fälle vorhanden, feste Beobachtungsfunktion. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Anforderung ist schärfer als eine hohe mittlere Erfolgsrate.

**KM-651 · LAW · Erkennbarkeit am frühen Signal**

> Eine perfekte Rückfragefunktion existiert genau dann, wenn der Fehlerstatus auf jeder Menge gleicher früher Codes konstant ist.

*Lean:* `Research.Clarification.observable` · *Geltung:* Binäres Prüfmodell mit beiden Fehlerzuständen und beliebig wählbarem Leser. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-650 · *Status:* bewiesen

*NERVA:* Diese Bedingung trennt Informationsmangel von einer schlecht gewählten Lesefunktion.

**KM-652 · IMP · Unvereinbare Meldepflichten**

> Bei gleichem Code für einen richtigen und einen falschen Fall scheitert jeder darauf beschränkte G19-Leser.

*Lean:* `Research.Clarification.identical_code` · *Geltung:* Zwei Beobachtungen mit verschiedenem Fehlerbit. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-651 · *Status:* bewiesen

*NERVA:* Zusätzliche Merkmale können die Unterscheidbarkeit ändern.

**KM-653 · NEC · Wirklicher Bedarf bei perfekter Trennung**

> Auf jeder endlichen Teilmenge stimmt bei G19 die Menge der markierten Fälle mit der Fehlermenge überein.

*Lean:* `Research.Clarification.perfect_still_asks` · *Geltung:* Beide Fehlerzustände im binären Gesamtgebiet. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-650 · *Status:* bewiesen

*NERVA:* Wird jede Markierung in eine Rückfrage umgesetzt, sind genau so viele Fragen wie Fehler nötig.

**KM-654 · LAW · Zwei Arten von Wechseln**

> Der Trefferunterschied eines Eingriffs ist die Berichtigung abzüglich des neu erzeugten Fehlers.

*Lean:* `Research.Clarification.events` · *Geltung:* Binäre Richtigkeit vor und nach dem Hinweis. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beide Richtungen einer Änderung sind zu zählen.

**KM-655 · NEC · Fehlerrisiko begrenzt den Ertrag**

> Die mögliche Verbesserung ist höchstens der Indikator eines anfänglichen Fehlers.

*Lean:* `Research.Clarification.risk_bound` · *Geltung:* Je Fall höchstens ein Treffer. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine bereits richtige Wahl kann höchstens erhalten bleiben.

**KM-656 · IMP · Risikoreihenfolge kann täuschen**

> Zwei Gruppen gleicher Größe können so beschaffen sein, dass die Gruppe mit mehr frühen Fehlern weniger durch Rückfragen gewinnt.

*Lean:* `Research.Clarification.risk_insufficient` · *Geltung:* Je zwei Entscheidungen, beliebige Wirkung des Hinweises. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Reihenfolge des Fehlerrisikos garantiert keine optimale Wahl des Hinweises.

**KM-657 · LAW · Vorzeichen einer lokalen Evidenz**

> Die Differenz zweier durch denselben positiven Nenner geteilter Zähler ist genau dann positiv, wenn der erste Zähler größer ist.

*Lean:* `Research.Clarification.normalized_sign` · *Geltung:* Rationale Zähler und positive gemeinsame Normierung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Vorzeichen eines einzelnen Kontakts entspricht der Bilanz seiner Erfahrungen.

**KM-658 · LAW · Wann ein Hinweis nützt**

> Ein positiver Trefferunterschied liegt genau beim Wechsel von falsch zu richtig vor.

*Lean:* `Research.Clarification.useful_only_after` · *Geltung:* Ein einzelner Versuch. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein bloßer Wechsel der Antwort genügt nicht.

**KM-659 · LAW · Grenze für die Zuverlässigkeit**

> Wenn echte Hinweise höheren Ertrag haben als falsch zugeordnete, ist ihre gewichtete Bilanz genau oberhalb der berechneten Mischungsschwelle positiv.

*Lean:* `Research.Clarification.reliability_threshold` · *Geltung:* Zwei rationale Erträge. Als Wahrscheinlichkeit wird der Mischanteil auf null bis eins eingeschränkt. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Formel trennt den Nutzen eines Hinweises von der Zuverlässigkeit des Dialogkanals.

**KM-660 · LAW · Ertrag einer Auswahl**

> Die Trefferzahl nach den Rückfragen ist die Anfangszahl plus die Summe der lokalen Änderungen auf der gewählten Teilmenge.

*Lean:* `Research.Clarification.net` · *Geltung:* Feste Anfangs- und Folgewahl je Fall im endlichen Gebiet. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-654 · *Status:* bewiesen

*NERVA:* Die Auswertung kann alle Varianten mit identischen Fällen vergleichen.

**KM-661 · NEC · Höchstens ein Gewinn je erfasstem Fehler**

> Die Trefferzahl nach dem Eingriff ist höchstens die Anfangszahl plus die Zahl der abgefragten frühen Fehler.

*Lean:* `Research.Clarification.repair_limit` · *Geltung:* Endliche Auswahl im Prüfgebiet. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-655, KM-660 · *Status:* bewiesen

*NERVA:* Auch unter perfekter Bearbeitung begrenzen die nicht erfassten Fehler den Endstand.

**KM-662 · LAW · Wirkungslose Bestätigung**

> Bleibt die Richtigkeit jedes Ausgangs gleich, erhält jede Frageauswahl die Trefferzahl.

*Lean:* `Research.Clarification.repeated` · *Geltung:* Die Folgewahl hat denselben Richtigkeitsstatus. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kopierte Hinweise bilden eine Kontrolle ohne Informationszuwachs.

**KM-663 · LAW · Ertrag der nächsten Rückfrage**

> Eine zusätzliche Frage verändert den Endstand genau um den lokalen Ertrag des neu gewählten Falls.

*Lean:* `Research.Clarification.one_more` · *Geltung:* Der neue Fall gehört zum Gebiet und wurde bisher nicht gewählt. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-660 · *Status:* bewiesen

*NERVA:* Ein größeres Budget kann bei ungünstiger Zuordnung schaden.

**KM-664 · LAW · Wirkung des Zurückweisens**

> Der Unterschied zwischen allen eingeholten und nur den angenommenen Hinweisen ist die Summe der Erträge der verworfenen Hinweise.

*Lean:* `Research.Clarification.guarding` · *Geltung:* Feste Entscheidungen bei Annahme oder Verzicht, angenommene Fälle sind eine Teilmenge. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-660 · *Status:* bewiesen

*NERVA:* Auch eine verworfene Antwort hat Aufwand verursacht.

**KM-665 · SUF · Optimalität einer oberen Auswahl**

> Wenn jeder nur in der gewählten Menge enthaltene Wert mindestens eine Schwelle erreicht und jeder nur in der Vergleichsmenge enthaltene Wert darunter oder darauf liegt, ist die gewählte Summe mindestens so groß.

*Lean:* `Research.Clarification.same_cost` · *Geltung:* Zwei endliche Auswahlen gleicher Größe und rationale Werte. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Rangfolge muss den tatsächlich relevanten Wert trennen.

**KM-666 · SUF · Verlust bei ungenauer Schätzung**

> Eine nach Schätzwerten getrennte Auswahl verliert gegenüber einer gleich großen Alternative höchstens das Doppelte der Auswahlgröße mal Fehlerschranke.

*Lean:* `Research.Clarification.proxy_regret` · *Geltung:* Einseitige Schranken der Schätzfehler auf beiden Mengen und eine trennende Schwelle. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken · *Hängt ab von:* KM-665 · *Status:* bewiesen

*NERVA:* Die Fehlerschranken müssen separat nachgewiesen werden. Eine gute Durchschnittsgenauigkeit reicht nicht aus.

**KM-667 · IMP · Eine erkannte Lücke kann offen bleiben**

> Es gibt eine richtige und eine falsche Anfangswahl, bei denen nur die falsche abzufragen die Trefferzahl erhält und die richtige abzufragen sie verschlechtert.

*Lean:* `Research.Clarification.perfect_can_waste` · *Geltung:* Zwei Fälle mit jeweils unzutreffendem Folgesignal. · *Annahmen:* — · *Ziele:* G19 Erkennen eigener Wissenslücken, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Perfekte Erkennung und wirksame Korrektur sind verschiedene Fähigkeiten.

**KM-668 · LAW · Ständige Wortaktivität**

> Ein durchgehend aktiver erster Eingang liefert nach Abzug der gemeinsamen Grundhäufigkeit keinen positiven Beitrag.

*Lean:* `Research.Clarification.no_contrast` · *Geltung:* Positive Paarzahl und gemeinsame Anzahl gleich der zweiten Einzelanzahl. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine ständig aktive Wortzelle unterscheidet keine Hinweise.

**KM-669 · LAW · Bedingung für eine neue Wortverbindung**

> Nach Zentrierung bleibt genau dann ein positiver Beitrag, wenn die gemeinsame Anzahl mal Paarzahl größer als das Produkt der Einzelzahlen ist.

*Lean:* `Research.Clarification.above_chance` · *Geltung:* Rationale Häufigkeiten und positive Paarzahl vor der Wurzelnormierung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Bedingung beschreibt eine Koinzidenz oberhalb der rechnerischen Grundrate.

**KM-670 · LAW · Treffer nach beobachteter Eingabe**

> Die Zahl richtiger Abrufe ist die Summe der Häufigkeiten der zugewiesenen Zielklasse über die belegten Eingaben.

*Lean:* `Research.Clarification.group_recall` · *Geltung:* Endliche Beobachtungsmenge, ein Ziel pro belegter Eingabe. Fehlender Eintrag zählt als Enthaltung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehrfach auftretende Beispiele bestimmen den Nutzen eines belegten Platzes.

**KM-671 · SUF · Häufigste Antwort je Eingabe**

> Es gibt eine Wahl, die für jeden Eingabecode die Häufigkeit der zugeordneten Antwort maximiert.

*Lean:* `Research.Clarification.modal_exists` · *Geltung:* Endliche nichtleere Zielmenge. Gleiche Häufigkeiten sind erlaubt. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Liefert eine theoretische Referenz, die alle Zielklassen kennen darf.

**KM-672 · LAW · Beste Belegung bei vorgegebener Platzzahl**

> Liegen die Häufigkeiten der gewählten Mehrheiten oberhalb und die der ausgelassenen unterhalb einer gemeinsamen Schwelle, jeweils einschließlich Gleichheit, ist die Wahl optimal.

*Lean:* `Research.Clarification.optimal_keys` · *Geltung:* Vergleich gleich großer Mengen. Pro belegtem Code ist die häufigste Antwort abrufbar. Die Rangbedingung genügt auf den beiden Differenzmengen. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-670, KM-665 · *Status:* bewiesen

*NERVA:* Die Abweichung vom erreichbaren Wert lässt sich getrennt vom Informationsverlust messen.

**KM-673 · LAW · Verdopplung eines Reizes**

> Die gemeinsame Häufigkeit eines Codes und einer Klasse bleibt beim Ersetzen des Codes durch zwei identische Kopien erhalten.

*Lean:* `Research.Clarification.duplicate_frequency` · *Geltung:* Gleiche Daten und deterministisches Kopieren ohne zusätzliche Information. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein zweiter Eingang mit derselben Information löst widersprüchliche Beobachtungen nicht auf.

**KM-674 · LAW · Perfekter Abruf und Platzbedarf**

> Vollständiger korrekter Abruf ist genau dann möglich, wenn alle beobachteten Codes Platz finden und jede Klasse auf jedem Code eindeutig festliegt.

*Lean:* `Research.Clarification.exact_recall_iff` · *Geltung:* Endliche Beobachtungsmenge, nichtleere Zielmenge und eine feste Klasse pro belegtem Code. Ohne Eintrag keine Antwort. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Trennt die notwendige Speicherkapazität von der notwendigen Unterscheidbarkeit durch die Sensorik.

**KM-675 · LAW · Identische Wiederholungen**

> Beliebig viele gleiche Beobachtungen im neuen Kontext erzeugen in beiden Welten dieselbe Liste.

*Lean:* `Research.RoleMemory.identical_new` · *Geltung:* Zwei Kontexte, gemeinsame Vorgeschichte, zwei mögliche Welten mit wahrer Antwort im neuen Kontext. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Anzahl und Skalierung ersetzen den fehlenden Hinweis auf die frühere Verwendung nicht.

**KM-676 · IMP · Unentscheidbarkeit aus der neuen Verwendung**

> Kein Leser der neuen Beobachtungen allein gibt für die frühere Verwendung in beiden Welten die richtige Antwort.

*Lean:* `Research.RoleMemory.impossible` · *Geltung:* Zwei Kontexte, gemeinsame Vorgeschichte, zwei mögliche Welten mit wahrer Antwort im neuen Kontext. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein beliebig großer deterministischer Speicher sieht denselben Verlauf.

**KM-677 · LAW · Welche Rückfrage entscheidet**

> Eine Beobachtung genügt zur sicheren Rekonstruktion des früheren Werts genau dann, wenn ihr Kontext der frühere ist.

*Lean:* `Research.RoleMemory.informative_iff` · *Geltung:* Zwei Kontexte, gemeinsame Vorgeschichte, zwei mögliche Welten mit wahrer Antwort im neuen Kontext. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gibt das Ziel einer informativen Rückfrage an.

**KM-678 · LAW · Drei Viertel im ausgewogenen Paar**

> Bei p + q ≤ 1 ist der mittlere Trefferanteil aus zwei sicheren neuen und den alten Treffern p und q höchstens drei Viertel.

*Lean:* `Research.RoleMemory.balanced_ceiling` · *Geltung:* Gleichgewichtete Welten und Kontexte, gleiche Antwortverteilung auf den ununterscheidbaren alten Anfragen. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt auch randomisierte Entscheidungen und Enthaltungen.

**KM-679 · LAW · Sofortiger Abruf**

> Unmittelbar nach einer Lektion liefert deren Kontext den unterrichteten Wert.

*Lean:* `Research.RoleMemory.latest` · *Geltung:* Binäre Rollen und zwei Kontexte, deterministischer Speicher ohne Platzmangel. Korrekte Lektionen, keine spontane Änderung. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Prüft die jüngste Korrektur für alle Zustände.

**KM-680 · LAW · Halten bei Pause**

> Beliebig viele leere Schritte erhalten den ganzen Zustand.

*Lean:* `Research.RoleMemory.delay` · *Geltung:* Binäre Rollen und zwei Kontexte, deterministischer Speicher ohne Platzmangel. Korrekte Lektionen, keine spontane Änderung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Pause löst einen offenen Konflikt nicht auf.

**KM-681 · LAW · Revision am Ursprung**

> Der ursprünglich gelernte Kontext kann eine gemeinsame Antwort unmittelbar ersetzen.

*Lean:* `Research.RoleMemory.same_source` · *Geltung:* Binäre Rollen und zwei Kontexte, deterministischer Speicher ohne Platzmangel. Korrekte Lektionen, keine spontane Änderung. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein anderer Wert in derselben Verwendung ist eine Revision.

**KM-682 · LAW · Erster Konflikt**

> Die Folge links falsch und rechts wahr führt aus dem leeren Speicher zur offenen Prüfung links.

*Lean:* `Research.RoleMemory.one_ambiguity` · *Geltung:* Binäre Rollen und zwei Kontexte, deterministischer Speicher ohne Platzmangel. Korrekte Lektionen, keine spontane Änderung. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Trennung beginnt nach zwei Beobachtungen.

**KM-683 · LAW · Wiederholung ist keine Bestätigung**

> Beliebig viele Wiederholungen des neuen Werts rechts lassen die Prüfung links offen.

*Lean:* `Research.RoleMemory.no_confirmation` · *Geltung:* Binäre Rollen und zwei Kontexte, deterministischer Speicher ohne Platzmangel. Korrekte Lektionen, keine spontane Änderung. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine weitere Kopie beseitigt die Unsicherheit nicht.

**KM-684 · SUF · Frühere Verwendung nochmals beobachten**

> Die richtige Beobachtung links stellt beide Antworten für beide möglichen Welten her.

*Lean:* `Research.RoleMemory.recheck` · *Geltung:* Binäre Rollen und zwei Kontexte, deterministischer Speicher ohne Platzmangel. Korrekte Lektionen, keine spontane Änderung. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeigt, wann die Rückfrage im Modell ausreicht.

**KM-685 · LAW · Freigabe nach Bestätigung**

> Bei einem gemeinsamen Wechsel genügt nach der Prüfung ein Platz, bei fortbestehendem Unterschied bleiben zwei belegt.

*Lean:* `Research.RoleMemory.release` · *Geltung:* Binäre Rollen und zwei Kontexte, deterministischer Speicher ohne Platzmangel. Korrekte Lektionen, keine spontane Änderung. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Konflikt beeinflusst die verfügbare Kapazität.

**KM-686 · LAW · Lokale Änderung am Paar**

> Nach der Trennung lässt eine Lektion rechts den linken Wert unverändert.

*Lean:* `Research.RoleMemory.write_local` · *Geltung:* Binäre Rollen und zwei Kontexte, deterministischer Speicher ohne Platzmangel. Korrekte Lektionen, keine spontane Änderung. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schützt bereits getrennte Verwendungen.

**KM-687 · LAW · Trennung aus leerem Speicher**

> Drei vorgegebene Beobachtungen bilden ein getrenntes Paar mit linkem Wert wahr und rechtem Wert falsch.

*Lean:* `Research.RoleMemory.formed` · *Geltung:* Binäre Rollen und zwei Kontexte, deterministischer Speicher ohne Platzmangel. Korrekte Lektionen, keine spontane Änderung. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der benötigte Zustand ist erreichbar.

**KM-688 · LAW · Erhalt über ganze Unterrichtsfolgen**

> Nach der Trennung bleibt ein Paar mit linkem Wert wahr erhalten, sofern nur rechts gelehrt oder pausiert wird.

*Lean:* `Research.RoleMemory.retained` · *Geltung:* Binäre Rollen und zwei Kontexte, deterministischer Speicher ohne Platzmangel. Korrekte Lektionen, keine spontane Änderung. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Sichert den alten Eintrag für jede zulässige Vorgeschichte.

**KM-689 · SUF · Revidierbares Wissen nach Trennung**

> Das binäre System erfüllt G9 mit Abstand eins und einem Schritt zur Korrektur bei beliebiger anschließender Pause.

*Lean:* `Research.RoleMemory.revisable` · *Geltung:* Binäre Rollen und zwei Kontexte, deterministischer Speicher ohne Platzmangel. Korrekte Lektionen, keine spontane Änderung. · *Annahmen:* — · *Ziele:* G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbindet die Konfliktregel mit dem projektweiten Kriterium für Lernstabilität.

**KM-690 · LAW · Exakte Platzbedingung**

> Alle vorläufigen Einträge passen genau dann, wenn die freien Plätze mindestens der rekursiven Spitzenbelegung entsprechen.

*Lean:* `Research.RoleMemory.fits_iff` · *Geltung:* Ein Grundplatz je Wort. Nacheinander geprüfte Konflikte mit je einem vorläufigen Zusatzplatz und sofortiger Freigabe bei Einigung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bemisst die Reserve vor dem ersten Konflikt.

**KM-691 · LAW · Endbelegung und Reserve**

> Die zusätzliche Spitzenbelegung liegt zwischen der dauerhaften Zusatzbelegung und dieser Zahl plus eins.

*Lean:* `Research.RoleMemory.occupancy` · *Geltung:* Ein Grundplatz je Wort. Nacheinander geprüfte Konflikte mit je einem vorläufigen Zusatzplatz und sofortiger Freigabe bei Einigung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begrenzt den Platzbedarf für offene Rückfragen.

**KM-692 · LAW · Spitze bei der letzten Aufnahme**

> Für eine nichtleere Folge entspricht der Bedarf der dauerhaften Zusatzbelegung vor dem letzten Element plus eins.

*Lean:* `Research.RoleMemory.final_item` · *Geltung:* Ein Grundplatz je Wort. Nacheinander geprüfte Konflikte mit je einem vorläufigen Zusatzplatz und sofortiger Freigabe bei Einigung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der spätere Ausgang der letzten Frage ist für die Aufnahme unerheblich.

**KM-693 · IMP · Die Endbelegung reicht als Kriterium nicht aus**

> Zwei Reihenfolgen mit gleichem Endbedarf unterscheiden sich in der Durchführbarkeit mit nur einem freien Platz.

*Lean:* `Research.RoleMemory.same_end_different_peak` · *Geltung:* Ein Grundplatz je Wort. Nacheinander geprüfte Konflikte mit je einem vorläufigen Zusatzplatz und sofortiger Freigabe bei Einigung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Warteschlange kann einen Engpass verdecken.

**KM-694 · SUF · Schutz durch getrennte Adressen**

> Ein einzelner Schreibzugriff lässt den Abruf an einer anderen Adresse unverändert.

*Lean:* `Research.RoleMemory.safe_elsewhere` · *Geltung:* Deterministischer Abruf und ein punktuelles Überschreiben ohne andere Änderungen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das gilt für die Adressen selbst, auch bei mehreren Abbildungen derselben Eingabe.

**KM-695 · LAW · Nebenwirkung bei gleicher Adresse**

> Ein vom bisherigen Wert abweichender Eintrag verändert den Abruf jeder zweiten Verwendung mit derselben Adresse.

*Lean:* `Research.RoleMemory.shared_damage` · *Geltung:* Deterministischer Abruf und ein punktuelles Überschreiben ohne andere Änderungen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Wortkorrektur kann viele vorher korrekte Sätze treffen.

**KM-696 · LAW · Grenze vollständiger Anfragen**

> Der Treffer für die ganze Anfrage liegt höchstens beim Treffer jeder einzelnen Teilaufgabe.

*Lean:* `Research.RoleMemory.frame_ceiling` · *Geltung:* Binäre Exaktheit der Absicht und der vollständigen Menge markierter Spannen. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begrenzt die gemeinsame Güte durch Absicht und Argumente.

**KM-697 · LAW · Wann eine Rollenkorrektur hilft**

> Eine reine Änderung der Argumente erhöht den Gesamttreffer genau bei richtiger Absicht und Wechsel von falschen zu richtigen Argumenten.

*Lean:* `Research.RoleMemory.correction_needs_intent` · *Geltung:* Binäre Exaktheit der Absicht und der vollständigen Menge markierter Spannen. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine falsche Absicht begrenzt den Nutzen der zweiten Stufe.

**KM-698 · SUF · Übereinstimmende Rangfolgen**

> Eine Option, die beide Leser mindestens so hoch wie eine andere bewerten, behält diesen Vergleich bei jeder konvexen Mischung.

*Lean:* `Research.RoleMemory.agreement` · *Geltung:* Rationale Werte für dieselben zwei Kandidaten. Der erste Leser hat das Gewicht eins minus p, der zweite p. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gilt für gemeinsame Kandidaten und vergleichbare Gesamtwerte.

**KM-699 · LAW · Umschlagpunkt der Mischung**

> Bei entgegengesetzten strikten Rangfolgen gewinnt die erste Option genau unterhalb des Anteils ihres ersten Vorsprungs an der Summe beider Vorsprünge.

*Lean:* `Research.RoleMemory.role_switch` · *Geltung:* Rationale Werte für dieselben zwei Kandidaten. Der erste Leser hat das Gewicht eins minus p, der zweite p. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Übergang zwischen Lesern kann die gewählte Rollenfolge wechseln.

**KM-700 · LAW · Grenze des Rücksignals**

> Genau bei g·b > 8·a + h wählt das Relais die zweite Absicht.

*Lean:* `Research.RoleFeedback.crossing` · *Geltung:* Ganzzahlige Lücke a, gerichtete Rückdifferenz b, Verstärkung g und Reserve h des Zwei-Kandidaten-Relais. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbindet die quantisierten Differenzen mit der gemessenen Entscheidung.

**KM-701 · LAW · Gleichstand am Relais**

> Bei gleicher Anregung und Hemmung bleibt die erste Entscheidung bestehen.

*Lean:* `Research.RoleFeedback.tie` · *Geltung:* Ganzzahlige Lücke a, gerichtete Rückdifferenz b, Verstärkung g und Reserve h des Zwei-Kandidaten-Relais. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Grenzfälle dürfen keine zusätzlichen Korrekturen erzeugen.

**KM-702 · SUF · Abgestellter Rückweg**

> Bei ausgeschalteter Rückleitung und nichtnegativer Reserve und Ausgangsdifferenz bleibt die erste Wahl unverändert.

*Lean:* `Research.RoleFeedback.silence` · *Geltung:* Ganzzahlige Lücke a, gerichtete Rückdifferenz b, Verstärkung g und Reserve h des Zwei-Kandidaten-Relais. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Legt die Kontrollbedingung bei unveränderter Verschaltung fest.

**KM-703 · NEC · Notwendige Unterstützung**

> Ein Wechsel bei nichtnegativen g, h und a benötigt einen positiven Vorsprung der zweiten Absicht im Rückweg.

*Lean:* `Research.RoleFeedback.positive` · *Geltung:* Ganzzahlige Lücke a, gerichtete Rückdifferenz b, Verstärkung g und Reserve h des Zwei-Kandidaten-Relais. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein unpassendes Rücksignal lässt sich durch bloße Verstärkung nicht retten.

**KM-704 · LAW · Stärkere Rückleitung**

> Wenn das Relais bereits feuert, bleibt es bei gleichem Eingang und höherer nichtnegativer Verstärkung aktiv.

*Lean:* `Research.RoleFeedback.raise_gain` · *Geltung:* Ganzzahlige Lücke a, gerichtete Rückdifferenz b, Verstärkung g und Reserve h des Zwei-Kandidaten-Relais. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begrenzt die mögliche Reihenfolge der Wechsel im Versuch.

**KM-705 · LAW · Weniger Hemmung**

> Ein Wechsel bleibt bei Verringerung der Reserve bestehen.

*Lean:* `Research.RoleFeedback.lower_hold` · *Geltung:* Ganzzahlige Lücke a, gerichtete Rückdifferenz b, Verstärkung g und Reserve h des Zwei-Kandidaten-Relais. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein niedrigerer Schwellenwert kann auch schädliche Wechsel erhalten.

**KM-706 · LAW · Gemeinsame Zustimmung**

> Unter nichtnegativer Verstärkung entspricht die Entscheidung beim kleineren Rücksignal genau der Konjunktion beider Einzelentscheidungen.

*Lean:* `Research.RoleFeedback.minimum` · *Geltung:* Ganzzahlige Lücke a, gerichtete Rückdifferenz b, Verstärkung g und Reserve h des Zwei-Kandidaten-Relais. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Lässt sich zur Absicherung gegen Umkehr durch erneute Rollenwahl verwenden.

**KM-707 · LAW · Rundungsfehler der Rückleitung**

> Höchstens eine halbe Einheit Fehler pro Abstand bewirkt höchstens (g + 8) / 2 Einheiten Fehler der Nettowirkung.

*Lean:* `Research.RoleFeedback.round_error` · *Geltung:* Rationale Werte, g nichtnegativ und höchstens eine halbe Einheit Fehler pro Abstand vor einer möglichen Begrenzung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gibt der numerischen Prüfung einen Abstand von der Schaltgrenze.

**KM-708 · SUF · Stabiler Wechsel bei Rundung**

> Eine positive Überschreitung um mehr als (g + 8) / 2 hält die gerundete Wirkung über der Schwelle.

*Lean:* `Research.RoleFeedback.robust_on` · *Geltung:* Rationale Werte, g nichtnegativ und höchstens eine halbe Einheit Fehler pro Abstand vor einer möglichen Begrenzung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Trennt sichere Wechsel von kritischen Fällen.

**KM-709 · SUF · Stabiler Erhalt bei Rundung**

> Eine Unterschreitung um mindestens (g + 8) / 2 schützt die ursprüngliche Wahl auch nach Rundung.

*Lean:* `Research.RoleFeedback.robust_off` · *Geltung:* Rationale Werte, g nichtnegativ und höchstens eine halbe Einheit Fehler pro Abstand vor einer möglichen Begrenzung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die nichtstrikte Seite folgt aus dem Erhalt bei Gleichstand.

**KM-710 · LAW · Zwei stabile Deutungen**

> Genau dann bleiben beide Anfangszustände erhalten, wenn die erste Sicht zur ersten und die zweite Sicht zur zweiten Antwort führt.

*Lean:* `Research.RoleFeedback.stationary` · *Geltung:* Deterministische Abbildung zweier Zustände bei unverändertem ersten Angebot und festen Rücksignalen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch zwei lokal stabile Antworten garantieren keine eindeutige Deutung.

**KM-711 · LAW · Fehlender Fixpunkt**

> Genau dann fehlt ein Fixpunkt, wenn die erste Sicht die zweite Wahl auslöst und die zweite Sicht zur ersten zurückführt.

*Lean:* `Research.RoleFeedback.oscillation` · *Geltung:* Deterministische Abbildung zweier Zustände bei unverändertem ersten Angebot und festen Rücksignalen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erkennt einen möglichen Wechselzyklus aus nur zwei Auswertungen.

**KM-712 · LAW · Wechsel in jedem Schritt**

> Für die Umkehrabbildung aus dem ersten Zustand liegen alle geraden Schritte beim ersten und alle ungeraden beim zweiten Zustand.

*Lean:* `Research.RoleFeedback.alternates` · *Geltung:* Deterministische Abbildung zweier Zustände bei unverändertem ersten Angebot und festen Rücksignalen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine zusätzliche Runde kann das Ergebnis systematisch umkehren.

**KM-713 · LAW · Dauerhafter Wechsel**

> Die zweite Antwort besteht von Schritt eins an dauerhaft genau dann, wenn beide Sichten die zweite Antwort tragen.

*Lean:* `Research.RoleFeedback.stable_switch` · *Geltung:* Deterministische Abbildung zweier Zustände bei unverändertem ersten Angebot und festen Rücksignalen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die konservative Zusatzkontrolle unabhängig von ihrem Testergebnis.

**KM-714 · IMP · Ein Schritt reicht als Stabilitätsbeleg nicht aus**

> Eine konkrete Rückleitung wechselt im ersten Schritt und kehrt im zweiten zurück.

*Lean:* `Research.RoleFeedback.one_shot_risk` · *Geltung:* Deterministische Abbildung zweier Zustände bei unverändertem ersten Angebot und festen Rücksignalen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeigt, warum der einmalige Wechsel keine Stabilität bescheinigt.

**KM-715 · NEC · Grenze der beiden Angebote**

> Ein richtiges Ergebnis durch Auswahl verlangt mindestens eine richtige angebotene Antwort.

*Lean:* `Research.RoleFeedback.ceiling` · *Geltung:* Zwei vollständige Vorschläge, Wechsel bei ganzzahliger Stärke strikt über der Schwelle. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begrenzt die mögliche Verbesserung unabhängig von der Anzahl weiterer Auswahlzellen.

**KM-716 · LAW · Trefferbedingung pro Anfrage**

> Der erreichbare Treffer wird genau bei Schutz der ersten und Annahme der zweiten jeweils allein richtigen Antwort erreicht.

*Lean:* `Research.RoleFeedback.exact_at` · *Geltung:* Zwei vollständige Vorschläge, Wechsel bei ganzzahliger Stärke strikt über der Schwelle. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch paarweise falsche Angebote gehen in die Bilanz ein.

**KM-717 · LAW · Exakte Schutzschwelle**

> Eine Schwelle liegt genau dann mindestens beim berechneten Schutzwert, wenn sie nichtnegativ ist und alle schädlichen Wechsel blockiert.

*Lean:* `Research.RoleFeedback.protect_le` · *Geltung:* Endliche Liste fester Angebote und ihrer Treffer, Schwellen ab null. Der Schutzwert verwendet die richtigen Antworten. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gibt das kleinste sichere Hindernis auf den beobachteten Fällen an.

**KM-718 · LAW · Vollständig ausgenutzte Angebote**

> Die Obergrenze ist bei einer Schwelle genau dann erreicht, wenn diese mindestens beim Schutzwert und unter jeder nützlichen Wechselstärke liegt.

*Lean:* `Research.RoleFeedback.best_iff` · *Geltung:* Endliche Liste fester Angebote und ihrer Treffer, Schwellen ab null. Der Schutzwert verwendet die richtigen Antworten. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Markiert das gesamte zulässige Intervall für die perfekte Auswahl.

**KM-719 · LAW · Existenz einer fehlerfreien Auswahl**

> Eine geeignete nichtnegative Schwelle existiert genau dann, wenn jeder nützliche Wechsel den Schutzwert übertrifft.

*Lean:* `Research.RoleFeedback.separable` · *Geltung:* Endliche Liste fester Angebote und ihrer Treffer, Schwellen ab null. Der Schutzwert verwendet die richtigen Antworten. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Trennt ungeeignete Einstellungen von einer unzureichenden Ordnung des Rücksignals.

**KM-720 · IMP · Konflikt der Signalreihenfolge**

> Ein nützlicher Wechsel mit höchstens derselben Stärke wie ein schädlicher schließt perfekte Auswahl per Schwelle aus.

*Lean:* `Research.RoleFeedback.blocked` · *Geltung:* Endliche Liste fester Angebote und ihrer Treffer, Schwellen ab null. Der Schutzwert verwendet die richtigen Antworten. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein einziges Gegenbeispiel kann die Unmöglichkeit für diese Verstärkung zeigen.

**KM-721 · LAW · Bilanz nach Rückmeldung**

> Treffer nach Rückmeldung plus Verluste sind gleich ursprünglichen Treffern plus Gewinnen.

*Lean:* `Research.RoleFeedback.balance` · *Geltung:* Endliche Liste fester Angebote und ihrer Treffer. Die Schutzschwelle wird rückblickend aus diesen Daten bestimmt. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Prüft die Zählung ohne Differenzen natürlicher Zahlen.

**KM-722 · LAW · Exakter Vorteil der Rückmeldung**

> Die Gesamtzahl richtiger Antworten steigt genau dann, wenn die Gewinne die Verluste übersteigen.

*Lean:* `Research.RoleFeedback.improves_iff` · *Geltung:* Endliche Liste fester Angebote und ihrer Treffer. Die Schutzschwelle wird rückblickend aus diesen Daten bestimmt. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zahl der Wechsel allein reicht als Leistungsmaß nicht aus.

**KM-723 · SUF · Keine Verluste beim Schutzwert**

> Die aus der Liste bestimmte Schutzschwelle erzeugt auf dieser Liste null Verluste.

*Lean:* `Research.RoleFeedback.zero_loss` · *Geltung:* Endliche Liste fester Angebote und ihrer Treffer. Die Schutzschwelle wird rückblickend aus diesen Daten bestimmt. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Diagnose mit Zielzugang gibt keine Garantie für unbekannte Fragen.

**KM-724 · IMP · Richtiges zweites Angebot ohne nutzbaren Vorsprung**

> Bei einer konkreten Beobachtung ist allein die zweite Antwort richtig und jede nichtnegative Schwelle verfehlt sie.

*Lean:* `Research.RoleFeedback.first_never_suffices` · *Geltung:* Ein konstruiertes Angebot mit Stärke null und nichtnegativer Schwelle. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verfügbares Wissen kann dem Rückweg unzugänglich bleiben.

**KM-725 · LAW · Wert zweier Rollenfolgen**

> Der Abstand der Pfadwerte ist das Skalarprodukt des Gewichtsvektors mit der Differenz der Kontaktzählungen.

*Lean:* `Research.PathUpdate.score_difference` · *Geltung:* Endlich viele Kontakte mit rationaler Wirksamkeit und unveränderter Kodierung. Ein einzelner Vergleich vor der zeitlichen Mittelung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehrfach genutzte Kontakte werden vor Festlegung der Schrittgröße zusammengefasst.

**KM-726 · LAW · Wirkung einer Korrektur**

> Eine Änderung entlang d um den Faktor s verändert den Wert jedes Abfragevektors v um s mal das Skalarprodukt von d und v.

*Lean:* `Research.PathUpdate.response` · *Geltung:* Endlich viele Kontakte mit rationaler Wirksamkeit und unveränderter Kodierung. Ein einzelner Vergleich vor der zeitlichen Mittelung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bestimmt gleichzeitig die Wirkung auf den geübten und auf fremde Pfade.

**KM-727 · LAW · Nichtnegative Größe des Schrittnenners**

> Die Summe der quadrierten Kontaktdifferenzen ist nichtnegativ.

*Lean:* `Research.PathUpdate.nonnegative` · *Geltung:* Endlich viele Kontakte mit rationaler Wirksamkeit und unveränderter Kodierung. Ein einzelner Vergleich vor der zeitlichen Mittelung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Legt den Nenner für die Normalisierung fest.

**KM-728 · LAW · Ununterscheidbare Kontaktzahlen**

> Die Summe der Quadrate verschwindet genau dann, wenn sämtliche Kontaktdifferenzen null sind.

*Lean:* `Research.PathUpdate.cancelled` · *Geltung:* Endlich viele Kontakte mit rationaler Wirksamkeit und unveränderter Kodierung. Ein einzelner Vergleich vor der zeitlichen Mittelung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei identischer Kontaktbelegung fehlt eine Richtung zum Trennen der Pfade.

**KM-729 · LAW · Begrenzte Schrittweite**

> Bei nichtnegativem Fehlbetrag liegt der Schritt zwischen null und eins.

*Lean:* `Research.PathUpdate.bounded` · *Geltung:* Endlich viele Kontakte mit rationaler Wirksamkeit und unveränderter Kodierung. Ein einzelner Vergleich vor der zeitlichen Mittelung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schützt die Schrittabstimmung gegen sehr große Fehlbeträge.

**KM-730 · LAW · Erzielter Vorsprung**

> Der eigene Abstand wächst genau um das Minimum aus Fehlbetrag und Summe der quadrierten Kontaktdifferenzen.

*Lean:* `Research.PathUpdate.achieved` · *Geltung:* Endlich viele Kontakte mit rationaler Wirksamkeit und unveränderter Kodierung. Ein einzelner Vergleich vor der zeitlichen Mittelung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Quantifiziert die tatsächlich erreichte Änderung für diesen Konkurrenten.

**KM-731 · LAW · Vollständiger Ausgleich des Fehlbetrags**

> Die gewünschte Änderung gelingt genau dann in einem Schritt, wenn der Fehlbetrag die Summe der quadrierten Kontaktdifferenzen nicht übersteigt.

*Lean:* `Research.PathUpdate.closes_iff` · *Geltung:* Endlich viele Kontakte mit rationaler Wirksamkeit und unveränderter Kodierung. Ein einzelner Vergleich vor der zeitlichen Mittelung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine einzelne Korrektur garantiert keinen Vorsprung gegenüber weiteren Konkurrenten.

**KM-732 · SUF · Schutz durch Orthogonalität**

> Ist die Kontaktdifferenz zur Abfrage orthogonal, bleibt deren Wert für jede Schrittgröße erhalten.

*Lean:* `Research.PathUpdate.untouched` · *Geltung:* Endlich viele Kontakte mit rationaler Wirksamkeit und unveränderter Kodierung. Ein einzelner Vergleich vor der zeitlichen Mittelung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Schutz kann auch bei teilweise gemeinsamen Kontakten gelten.

**KM-733 · LAW · Richtung der Nebenwirkung**

> Bei positivem Schritt sinkt ein anderer Pfadwert genau dann, wenn sein Abfragevektor ein negatives Skalarprodukt mit der Kontaktdifferenz hat.

*Lean:* `Research.PathUpdate.interference` · *Geltung:* Endlich viele Kontakte mit rationaler Wirksamkeit und unveränderter Kodierung. Ein einzelner Vergleich vor der zeitlichen Mittelung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeigt, wann Umlernen eine frühere Antwort schwächt.

**KM-734 · SUF · Kleinste quadratische Anpassung**

> Bei erreichbarem nichtnegativem Fehlbetrag hat der gewählte Schritt höchstens die quadratische Größe jeder anderen ausreichenden Änderung.

*Lean:* `Research.PathUpdate.closest` · *Geltung:* Endliche rationale Kontaktvektoren, fester Konkurrent, erreichbarer Fehlbetrag und Vergleich mit jeder hinreichenden Änderung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Minimiert die quadratische Änderung für genau ein festes Pfadpaar.

**KM-735 · LAW · Zweimalige Spiegelung**

> Zweimaliges Spiegeln eines Wortbereichs um das Satzende liefert den ursprünglichen Bereich.

*Lean:* `Research.SegmentMemory.mirror_twice` · *Geltung:* Nichtleere halboffene Wortbereiche innerhalb derselben endlichen Folge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt den Rückweg zu den Originalpositionen.

**KM-736 · LAW · Länge beim Rückwärtslesen**

> Die Länge eines Wortbereichs bleibt unter der Spiegelung erhalten.

*Lean:* `Research.SegmentMemory.same_length` · *Geltung:* Nichtleere halboffene Wortbereiche innerhalb derselben endlichen Folge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verhindert ein zusätzliches Wort am Rand.

**KM-737 · LAW · Umgekehrte Reihenfolge**

> Zwei Bereiche folgen genau dann ohne Überlappung aufeinander, wenn ihre Spiegelbilder in umgekehrter Folge ohne Überlappung liegen.

*Lean:* `Research.SegmentMemory.reversed_order` · *Geltung:* Nichtleere halboffene Wortbereiche innerhalb derselben endlichen Folge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch aneinander grenzende Angaben bleiben getrennt.

**KM-738 · LAW · Erhalt der Einschließung**

> Die Spiegelung erhält und reflektiert die Einschließung zweier Bereiche.

*Lean:* `Research.SegmentMemory.same_containment` · *Geltung:* Nichtleere halboffene Wortbereiche innerhalb derselben endlichen Folge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unterbereiche bleiben innerhalb der übergeordneten Angabe.

**KM-739 · SUF · Identifikation durch beide Richtungen**

> Gleiche Vorwärts- und Rückwärtsmarkierungen erzwingen dieselbe beidseitige Markierung des Wortes.

*Lean:* `Research.SegmentMemory.pair_identifies` · *Geltung:* Endliche Markierungsfolgen mit einer möglichen offenen Rolle je Seite. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Anfang und Ende eines einzelnen Wortes können beide erkannt werden.

**KM-740 · IMP · Lokaler Anfang ohne Endsignal**

> Für jede Rolle haben ein Einzelwort und der erste Teil einer längeren Angabe dieselbe lokale Anfangsmarkierung.

*Lean:* `Research.SegmentMemory.single_ambiguous` · *Geltung:* Endliche Markierungsfolgen mit einer möglichen offenen Rolle je Seite. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein einzelnes Anfangssignal genügt lokal nicht zur Bestimmung des Endes.

**KM-741 · LAW · Verknüpfung von Teilfolgen**

> Eine Folge ist an einer Trennstelle genau dann zulässig, wenn beide Teile mit demselben Zwischenzustand zulässig sind.

*Lean:* `Research.SegmentMemory.split` · *Geltung:* Endliche Markierungsfolgen mit einer möglichen offenen Rolle je Seite. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt ein gemeinsames Gedächtnis der offenen Rolle.

**KM-742 · LAW · Doppelte Richtungsumkehr**

> Zweimaliges Umdrehen der Reihenfolge samt Vertauschen der Fortsetzungsseiten lässt die Folge unverändert.

*Lean:* `Research.SegmentMemory.reversed_twice` · *Geltung:* Endliche Markierungsfolgen mit einer möglichen offenen Rolle je Seite. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beide Leser verwenden denselben Raum möglicher Markierungen.

**KM-743 · LAW · Zulässigkeit in beiden Richtungen**

> Eine Markierungsfolge ist zwischen zwei Randzuständen genau dann zulässig, wenn ihre Umkehr zwischen den vertauschten Zuständen zulässig ist.

*Lean:* `Research.SegmentMemory.fits_reverse` · *Geltung:* Endliche Markierungsfolgen mit einer möglichen offenen Rolle je Seite. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Kombination verlangt keine zusätzlichen erlaubten Folgen.

**KM-744 · SUF · Gemeinsamer bester Vorschlag**

> Ist derselbe Vorschlag in beiden Richtungen maximal, bleibt er für jede konvexe Mischung maximal.

*Lean:* `Research.SegmentMemory.common_winner` · *Geltung:* Exakte rationale Bewertungen auf derselben Kandidatenmenge mit den im Satz genannten Anteilen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontrolliert den Fall übereinstimmender Leser. Gleichstände bleiben möglich.

**KM-745 · LAW · Ausgleich der beiden Vorsprünge**

> Ein anderer Vorschlag überholt genau dann, wenn sein gewichteter Rückwärtsvorteil den gewichteten Vorwärtsnachteil übersteigt.

*Lean:* `Research.SegmentMemory.exchange` · *Geltung:* Exakte rationale Bewertungen auf derselben Kandidatenmenge mit den im Satz genannten Anteilen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erklärt einen Wechsel ohne Vergleich mit den Zielmarkierungen.

**KM-746 · SUF · Stabilität zwischen zwei Mischungen**

> Ist ein Vorschlag bei zwei Anteilen maximal, so ist er es für alle Anteile dazwischen.

*Lean:* `Research.SegmentMemory.interior` · *Geltung:* Exakte rationale Bewertungen auf derselben Kandidatenmenge mit den im Satz genannten Anteilen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Grenzt den Bereich sinnvoller neuer Gewichtungen ein.

**KM-747 · LAW · Dritte Lösung aus zwei Lesern**

> Bei drei Vorschlägen können beide Einzelbewertungen und ihr Mittel jeweils einen anderen eindeutigen Sieger haben.

*Lean:* `Research.SegmentMemory.new_solution` · *Geltung:* Exakte rationale Bewertungen auf derselben Kandidatenmenge mit den im Satz genannten Anteilen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein bloßer Schalter zwischen zwei Ausgaben kann diese Lösung verfehlen.

**KM-748 · SUF · Realisierbarer Optimalwert**

> Die rekursiv berechnete maximale Punktzahl wird von einer zulässigen Folge erreicht.

*Lean:* `Research.SegmentMemory.attainable` · *Geltung:* Endliche Folge von Schichten, jeweils nichtleere endliche Menge erlaubter Nachfolger und rationale Kanten- und Endwerte. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verhindert einen unerreichbaren rechnerischen Bestwert.

**KM-749 · NEC · Obere Grenze der zulässigen Folgen**

> Jede zulässige Folge hat höchstens den rückwärts berechneten Wert.

*Lean:* `Research.SegmentMemory.upper` · *Geltung:* Endliche Folge von Schichten, jeweils nichtleere endliche Menge erlaubter Nachfolger und rationale Kanten- und Endwerte. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Keine erlaubte Alternative wird im exakten Rekursionsmodell übergangen.

**KM-750 · LAW · Exakte gemeinsame Suche**

> Ein Wert ist genau dann das Rekursionsergebnis, wenn er erreichbar ist und alle erreichbaren Werte nach oben beschränkt.

*Lean:* `Research.SegmentMemory.exact_value` · *Geltung:* Endliche Folge von Schichten, jeweils nichtleere endliche Menge erlaubter Nachfolger und rationale Kanten- und Endwerte. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gibt das Prüfkriterium für die Suche nach der gemeinsamen Folge an.

**KM-751 · SUF · Unbenutzter Anfang**

> Zusätzliche Wörter am Anfang der Quelle erlauben weiterhin dieselbe Kopie mit gleich vielen Stücken.

*Lean:* `Research.SegmentMemory.extend` · *Geltung:* Endliche Wortlisten mit geordneten disjunkten nichtleeren Kopierstücken je Wert, ohne zusätzliche Grammatik. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine vorangestellte Anrede stört die Darstellbarkeit nicht.

**KM-752 · NEC · Reihenfolge der kopierten Wörter**

> Aus geordneten disjunkten Bereichen zusammengesetzte Werte bilden eine Teilfolge der Eingabe.

*Lean:* `Research.SegmentMemory.ordered` · *Geltung:* Endliche Wortlisten mit geordneten disjunkten nichtleeren Kopierstücken je Wert, ohne zusätzliche Grammatik. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Macht die Begrenzung auf Kopien empirisch überprüfbar.

**KM-753 · SUF · Darstellung jeder Teilfolge**

> Jede Teilfolge lässt sich mit einem Stück pro übernommenem Wort bilden.

*Lean:* `Research.SegmentMemory.construct` · *Geltung:* Endliche Wortlisten mit geordneten disjunkten nichtleeren Kopierstücken je Wert, ohne zusätzliche Grammatik. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch weit auseinanderliegende Wörter können einen Wert ergeben.

**KM-754 · LAW · Vollständiges Kriterium für Stücke**

> Eine Darstellung durch endlich viele geordnete Stücke existiert genau für Teilfolgen der Eingabe.

*Lean:* `Research.SegmentMemory.fragments_iff` · *Geltung:* Endliche Wortlisten mit geordneten disjunkten nichtleeren Kopierstücken je Wert, ohne zusätzliche Grammatik. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bestimmt die Grenze unabhängig von der Anzahl der auswählenden Neuronen.

**KM-755 · NEC · Anzahl der benötigten Wörter**

> Bei einer geordneten Kopie ist die Stückzahl höchstens die Ausgabelänge und diese höchstens die Eingabelänge.

*Lean:* `Research.SegmentMemory.bounded` · *Geltung:* Endliche Wortlisten mit geordneten disjunkten nichtleeren Kopierstücken je Wert, ohne zusätzliche Grammatik. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nichtleere Stücke können kein Wort innerhalb des Werts zweimal verwenden.

**KM-756 · LAW · Genau ein zusammenhängender Bereich**

> Ein nichtleerer Wert kann genau dann mit einem Stück kopiert werden, wenn er zusammenhängend in der Eingabe vorkommt.

*Lean:* `Research.SegmentMemory.one_iff` · *Geltung:* Endliche Wortlisten mit geordneten disjunkten nichtleeren Kopierstücken je Wert, ohne zusätzliche Grammatik. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beschreibt die engere Ausgabemöglichkeit vor dem Verbinden.

**KM-757 · IMP · Lücke zwischen zwei Wörtern**

> Die Folge aus erstem und drittem verschiedenem Symbol ist im konkreten Dreierbeispiel mit zwei Stücken darstellbar und mit einem unmöglich.

*Lean:* `Research.SegmentMemory.gap_witness` · *Geltung:* Endliche Wortlisten mit geordneten disjunkten nichtleeren Kopierstücken je Wert, ohne zusätzliche Grammatik. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeigt einen echten Zugewinn an darstellbaren Werten.

**KM-758 · NEC · Kopie aus einer Kopie**

> Ein aus kopierten Wörtern erneut kopierter Blattwert bleibt durch geordnete Stücke der ursprünglichen Quelle darstellbar.

*Lean:* `Research.SegmentMemory.nested_copy` · *Geltung:* Endliche Wortlisten mit geordneten disjunkten nichtleeren Kopierstücken je Wert, ohne zusätzliche Grammatik. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch mehrfach eingebettete Aufträge unterliegen derselben Wortgrenze.

**KM-759 · LAW · Ausführbare Prüfung der Blätter**

> Die Prüfung ist genau dann erfolgreich, wenn sich jeder Zielwert einzeln aus geordneten Textstücken gewinnen lässt.

*Lean:* `Research.SegmentMemory.accepts_iff` · *Geltung:* Endliche Wortlisten mit geordneten disjunkten nichtleeren Kopierstücken je Wert, ohne zusätzliche Grammatik. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Prüfung lässt gemeinsame Nutzung von Wörtern zwischen verschiedenen Blättern zu.

**KM-760 · LAW · Gemeinsame Tiefe der Kinder**

> Ein Knoten passt genau dann ins Budget, wenn seine Regel erlaubt ist und jedes Kind mit einer Ebene weniger auskommt.

*Lean:* `Research.TreeAssembly.branch` · *Geltung:* Endliche, bereits typisierte Kandidaten mit lokalen Regelnummern und einer Tiefengrenze für die Absichten. · *Annahmen:* — · *Ziele:* G7 Rekombination, G10 Hierarchische Repräsentationen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Geschwister teilen sich die Regeln und verbrauchen keine gegenseitige Tiefe.

**KM-761 · LAW · Vollständiges Kriterium für Baumaufbau**

> Für einen vorliegenden Baum genügen und erfordern die lokalen Schritte ausreichend Tiefe und die Verfügbarkeit jeder benötigten Regel.

*Lean:* `Research.TreeAssembly.build_iff` · *Geltung:* Endliche, bereits typisierte Kandidaten mit lokalen Regelnummern und einer Tiefengrenze für die Absichten. · *Annahmen:* — · *Ziele:* G7 Rekombination, G10 Hierarchische Repräsentationen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Trennt die Tiefe von der Abdeckung der Regeln.

**KM-762 · LAW · Ausführbarer Test des Baumaufbaus**

> Der rekursive Prüfer akzeptiert genau die innerhalb des Budgets aus erlaubten Regeln aufbaubaren Bäume.

*Lean:* `Research.TreeAssembly.accepts_iff` · *Geltung:* Endliche, bereits typisierte Kandidaten mit lokalen Regelnummern und einer Tiefengrenze für die Absichten. · *Annahmen:* — · *Ziele:* G7 Rekombination, G10 Hierarchische Repräsentationen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Prüft die abstrakte Kombination ab den Regelnummern.

**KM-763 · LAW · Monotonie des Tiefenbudgets**

> Ein aufbaubarer Baum bleibt bei zusätzlicher Tiefe aufbaubar.

*Lean:* `Research.TreeAssembly.more_levels` · *Geltung:* Endliche, bereits typisierte Kandidaten mit lokalen Regelnummern und einer Tiefengrenze für die Absichten. · *Annahmen:* — · *Ziele:* G7 Rekombination, G10 Hierarchische Repräsentationen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Auswahl einer gelernten Ausgabe kann sich dennoch verschlechtern.

**KM-764 · LAW · Monotonie der erlaubten Regeln**

> Jede Erweiterung der erlaubten Regeln erhält die Aufbaubarkeit bereits möglicher Bäume.

*Lean:* `Research.TreeAssembly.more_rules` · *Geltung:* Endliche, bereits typisierte Kandidaten mit lokalen Regelnummern und einer Tiefengrenze für die Absichten. · *Annahmen:* — · *Ziele:* G7 Rekombination, G10 Hierarchische Repräsentationen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage betrifft die Menge möglicher Ausgaben.

**KM-765 · IMP · Fehlende Regel bei beliebiger Tiefe**

> Fehlt eine benötigte lokale Regel im erlaubten Vorrat, scheitert der Aufbau bei jeder Tiefe.

*Lean:* `Research.TreeAssembly.untrained` · *Geltung:* Endliche, bereits typisierte Kandidaten mit lokalen Regelnummern und einer Tiefengrenze für die Absichten. · *Annahmen:* — · *Ziele:* G7 Rekombination, G10 Hierarchische Repräsentationen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gilt ausschließlich bei festem Regelvorrat. Freie Vorhersage von Rollen kann diesen überschreiten.

**KM-766 · NEC · Wertebereich des Teilbaumspeichers**

> Wenn der Abruf nur bekannte Teilbäume liefert, enthält auch jede Folge von Abrufen ausschließlich bekannte Kinder.

*Lean:* `Research.TreeAssembly.lookup_range` · *Geltung:* Schlüssel mit optionalem Abruf eines vollständigen Kindes. Wiederholte Schlüssel und beliebige endliche Abfragen sind zugelassen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Leser darf beliebig viele Schlüssel wählen.

**KM-767 · IMP · Neuer Teilbaum als Grenze des Abrufs**

> Fehlt ein benötigtes direktes Kind im Vorrat, kann kein Abruf ganzer gespeicherter Kinder die Zielfolge ausgeben.

*Lean:* `Research.TreeAssembly.missing_child` · *Geltung:* Schlüssel mit optionalem Abruf eines vollständigen Kindes. Wiederholte Schlüssel und beliebige endliche Abfragen sind zugelassen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schließt vollständige Treffer eines reinen Nachschlagespeichers in der Teilmenge aus.

**KM-768 · LAW · Vollständigkeit bei freier Schlüsselwahl**

> Eine Liste von Kindern ist genau dann abrufbar, wenn jedes benötigte Kind unter mindestens einem Schlüssel liegt.

*Lean:* `Research.TreeAssembly.cover_iff` · *Geltung:* Schlüssel mit optionalem Abruf eines vollständigen Kindes. Wiederholte Schlüssel und beliebige endliche Abfragen sind zugelassen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Über reale Eingaben und deren tatsächlich erreichbare Schlüssel ist zusätzlich zu entscheiden.

**KM-769 · LAW · Neue Kombination zweier gelernter Bäume**

> Es gibt zwei Beispiele, aus deren lokalen Regeln ein weiterer Baum mit zwei Ebenen entsteht, der mit nur einer Ebene unerreichbar bleibt.

*Lean:* `Research.TreeAssembly.recombination` · *Geltung:* Endliche, bereits typisierte Kandidaten mit lokalen Regelnummern und einer Tiefengrenze für die Absichten. · *Annahmen:* — · *Ziele:* G7 Rekombination, G10 Hierarchische Repräsentationen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Beispiel zeigt eine Möglichkeit der Darstellung. Ein Lernverfahren muss sie zusätzlich auswählen.

**KM-770 · LAW · Beschränkter Kontaktvektor**

> Die normierte Summe hat Länge höchstens eins, auch bei leerer Gruppe.

*Lean:* `Research.CategoryMemory.unit_bound` · *Geltung:* Reelle Skalarprodukträume, endliche Summen über Wörter und Kategorien. Der Nullvektor erhält Richtung null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt unbesetzte Zellen.

**KM-771 · LAW · Ausrichtung am Gruppenprofil**

> Die Projektion der Summe auf ihre eigene normierte Richtung erreicht ihre Länge.

*Lean:* `Research.CategoryMemory.exact_direction` · *Geltung:* Reelle Skalarprodukträume, endliche Summen über Wörter und Kategorien. Der Nullvektor erhält Richtung null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bestimmt den Beitrag einer Zelle zum Gruppierungswert.

**KM-772 · LAW · Schranke für eine beliebige Richtung**

> Die Projektion auf jede Richtung der Länge höchstens eins ist durch die Länge des Gruppenprofils beschränkt.

*Lean:* `Research.CategoryMemory.projection` · *Geltung:* Reelle Skalarprodukträume, endliche Summen über Wörter und Kategorien. Der Nullvektor erhält Richtung null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begrenzt den möglichen Summenstrom.

**KM-773 · LAW · Gleichheit von Wort- und Gruppenrechnung**

> Die Summe der projizierten Wortprofile ist gleich der Summe über die zugehörigen Gruppenprofile.

*Lean:* `Research.CategoryMemory.regroup` · *Geltung:* Reelle Skalarprodukträume, endliche Summen über Wörter und Kategorien. Der Nullvektor erhält Richtung null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbindet einzelne Entscheidungen mit dem Zielwert.

**KM-774 · LAW · Wert nach neuer Ausrichtung**

> Bei unveränderter Zuteilung erreicht die Ausrichtung an den Gruppensummen genau die Summe ihrer Längen.

*Lean:* `Research.CategoryMemory.optimum` · *Geltung:* Reelle Skalarprodukträume, endliche Summen über Wörter und Kategorien. Der Nullvektor erhält Richtung null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Neuberechnen der Zellkontakte realisiert diesen Wert.

**KM-775 · LAW · Obergrenze bei fester Zuordnung**

> Keine andere Wahl von Richtungen der Länge höchstens eins erzielt bei fester Zuteilung einen größeren Wert.

*Lean:* `Research.CategoryMemory.majorant` · *Geltung:* Reelle Skalarprodukträume, endliche Summen über Wörter und Kategorien. Der Nullvektor erhält Richtung null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet den zweiten Teilschritt des Lernens.

**KM-776 · SUF · Strenger Gewinn durch Wechsel**

> Ändert sich die Zuteilung und verbessert jeder Wechsler seine Projektion strikt, steigt der Gruppierungswert nach Neuausrichtung.

*Lean:* `Research.CategoryMemory.strict_gain` · *Geltung:* Reelle Skalarprodukträume, endliche Summen über Wörter und Kategorien. Der Nullvektor erhält Richtung null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt gleichzeitige Wechsel mehrerer Wörter.

**KM-777 · LAW · Monotonie ohne erzwungenen Wechsel**

> Die Regel mit strengem Vorteil für jeden Wechsel vermindert den Gruppierungswert nie.

*Lean:* `Research.CategoryMemory.nondecreasing` · *Geltung:* Reelle Skalarprodukträume, endliche Summen über Wörter und Kategorien. Der Nullvektor erhält Richtung null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Umfasst auch eine bereits stabile Zuteilung.

**KM-778 · LAW · Kein Wechsel bei bester Zuordnung**

> Unter Wahl einer besten Antwort und Wechsel nur bei striktem Vorteil bleibt die Belegung genau dann gleich, wenn jedes Wort bereits eine beste Zelle verwendet.

*Lean:* `Research.CategoryMemory.stationary` · *Geltung:* Reelle Skalarprodukträume, endliche Summen über Wörter und Kategorien. Der Nullvektor erhält Richtung null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erfasst Gleichstände.

**KM-779 · SUF · Endliche Zeit bis zum ersten Stillstand**

> Bei endlich vielen Wörtern und Zellen gibt es spätestens nach so vielen Übergängen wie möglichen Zuteilungen einen unveränderten Schritt.

*Lean:* `Research.CategoryMemory.finite_stage` · *Geltung:* Reelle Skalarprodukträume, endliche Summen über Wörter und Kategorien. Der Nullvektor erhält Richtung null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke ist keine praktische Laufzeitprognose.

**KM-780 · LAW · Positive Vergleichsgröße**

> Die zur Normalisierung verwendete ganze Zahl ist für jede Ladung mindestens eins.

*Lean:* `Research.CategoryMemory.size_positive` · *Geltung:* Nichtnegative ganzzahlige Ströme und Normquadrate, Nenner mindestens eins. Der alte Sieger hat bei Gleichstand Vorrang. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Leere Klassen verursachen keine Division durch null.

**KM-781 · LAW · Stille Antwort**

> Bei Strom null ist die normalisierte Aktivierung unabhängig von der Kontaktlänge null.

*Lean:* `Research.CategoryMemory.zero_current_activation` · *Geltung:* Nichtnegative ganzzahlige Ströme und Normquadrate, Nenner mindestens eins. Der alte Sieger hat bei Gleichstand Vorrang. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein unbesetzter Kanal erzeugt keinen positiven Vorschlag.

**KM-782 · LAW · Quadrat der Antwort**

> Die quadrierte normierte Antwort entspricht dem Quadrat des Stroms geteilt durch die Vergleichsgröße.

*Lean:* `Research.CategoryMemory.squared_response` · *Geltung:* Nichtnegative ganzzahlige Ströme und Normquadrate, Nenner mindestens eins. Der alte Sieger hat bei Gleichstand Vorrang. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vermeidet Wurzeln bei der Auswahl.

**KM-783 · LAW · Ganzzahliger Wettbewerb**

> Die strikte Ordnung nichtnegativer normalisierter Antworten stimmt mit dem Vergleich der ganzzahligen Kreuzprodukte überein.

*Lean:* `Research.CategoryMemory.wins_iff` · *Geltung:* Nichtnegative ganzzahlige Ströme und Normquadrate, Nenner mindestens eins. Der alte Sieger hat bei Gleichstand Vorrang. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vermeidet Rundung bei knappen Wechseln.

**KM-784 · LAW · Vergleich zweier Ausgänge**

> Der Gewinner eines Vergleichs hat die größere der beiden normierten Aktivierungen oder deren gemeinsamen Wert.

*Lean:* `Research.CategoryMemory.pick_max` · *Geltung:* Nichtnegative ganzzahlige Ströme und Normquadrate, Nenner mindestens eins. Der alte Sieger hat bei Gleichstand Vorrang. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beschreibt die einzelne Konkurrenz.

**KM-785 · LAW · Bisherige Antwort bleibt erreichbar**

> Die vollständige Suche liefert mindestens die ursprüngliche Aktivierung.

*Lean:* `Research.CategoryMemory.scan_bound` · *Geltung:* Nichtnegative ganzzahlige Ströme und Normquadrate, Nenner mindestens eins. Der alte Sieger hat bei Gleichstand Vorrang. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der bisherige Gewinner nimmt von Beginn an teil.

**KM-786 · LAW · Alle Angebote berücksichtigt**

> Jeder durchlaufene Kanal erreicht höchstens die Aktivierung des letztlich ausgewählten Kanals.

*Lean:* `Research.CategoryMemory.scan_covers` · *Geltung:* Nichtnegative ganzzahlige Ströme und Normquadrate, Nenner mindestens eins. Der alte Sieger hat bei Gleichstand Vorrang. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die vollständige Suche.

**KM-787 · NEC · Wechsel braucht strikten Vorsprung**

> Wenn sich die gewählte Zelle ändert, ist ihre Aktivierung strikt größer als die ursprüngliche.

*Lean:* `Research.CategoryMemory.strict_change` · *Geltung:* Nichtnegative ganzzahlige Ströme und Normquadrate, Nenner mindestens eins. Der alte Sieger hat bei Gleichstand Vorrang. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleichstand allein kann keinen Wechsel auslösen.

**KM-788 · LAW · Exaktes Behaltekriterium**

> Die Ausgangszelle bleibt genau dann gewählt, wenn kein Angebot in der Liste sie übertrifft.

*Lean:* `Research.CategoryMemory.retained` · *Geltung:* Nichtnegative ganzzahlige Ströme und Normquadrate, Nenner mindestens eins. Der alte Sieger hat bei Gleichstand Vorrang. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt eine direkte Prüfung der Endlage.

**KM-789 · LAW · Verbindung zum geometrischen Modell**

> Bei korrektem Strom und Normquadrat stimmt die Projektion mit der nach Wortmasse gewichteten Aktivierung überein.

*Lean:* `Research.CategoryMemory.calibrated` · *Geltung:* Nichtnegative ganzzahlige Ströme mit passender Projektion im reellen Skalarproduktraum und positiven Wortmassen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Kalibrierung ist Voraussetzung des Übergangs zu gemessenen Strömen.

**KM-790 · SUF · Zulässige Änderungen durch den Suchlauf**

> Bei positiver Wortmasse und passender Kalibrierung verbessert jeder tatsächliche Wechsel die Projektion strikt.

*Lean:* `Research.CategoryMemory.improves_scan` · *Geltung:* Nichtnegative ganzzahlige Ströme mit passender Projektion im reellen Skalarproduktraum und positiven Wortmassen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gilt auch bei einer Teilmenge der Angebote.

**KM-791 · SUF · Beste Projektion durch vollständige Suche**

> Eine vollständige Kandidatenliste liefert bei passender Kalibrierung die beste Projektion für jedes Wort.

*Lean:* `Research.CategoryMemory.best_scan` · *Geltung:* Nichtnegative ganzzahlige Ströme mit passender Projektion im reellen Skalarproduktraum und positiven Wortmassen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Liste muss alle Zellen enthalten.

**KM-792 · SUF · Wertgewinn des konkreten Vergleichs**

> Bei passender Kalibrierung steigt der Gruppierungswert bei jeder geänderten Belegung aus der ganzzahligen Suche.

*Lean:* `Research.CategoryMemory.scan_gain` · *Geltung:* Nichtnegative ganzzahlige Ströme mit passender Projektion im reellen Skalarproduktraum und positiven Wortmassen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Überträgt das geometrische Kriterium auf den ausführbaren Vergleich.

**KM-793 · SUF · Dauerhafter Stillstand**

> Eine feste deterministische Übergangsfunktion belässt eine einmal unveränderte Belegung auch in allen weiteren Schritten.

*Lean:* `Research.CategoryMemory.permanent` · *Geltung:* Deterministische, zeitlich unveränderte Fortschreibung eines Zustands. · *Annahmen:* — · *Ziele:* G0 Stabilität, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gilt bei unveränderten Eingängen und Regeln.

**KM-794 · NEC · Trennbarkeit durch den Gruppencode**

> Eine fehlerfreie Ausgabe allein aus der Gruppennummer erfordert gleiche Ziele für Wörter derselben Gruppe.

*Lean:* `Research.CategoryMemory.necessary` · *Geltung:* Deterministische Abbildung aus einem Gruppencode auf ein vorgegebenes Ziel. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Betrifft eine reine Gruppenausgabe.

**KM-795 · LAW · Existenz eines Lesers für Gruppen**

> Bei nichtleerer Zielmenge existiert ein fehlerfreier Leser genau dann, wenn die Ziele innerhalb jeder Gruppe übereinstimmen.

*Lean:* `Research.CategoryMemory.recoverable` · *Geltung:* Deterministische Abbildung aus einem Gruppencode auf ein vorgegebenes Ziel. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Liefert eine prüfbare Grenze der Verdichtung.

**KM-796 · LAW · Zusatzmerkmale erhalten die Darstellbarkeit**

> Jeder korrekte Gruppenleser lässt sich auch auf dem Paar aus Gruppe und zusätzlichem Merkmal realisieren.

*Lean:* `Research.CategoryMemory.refinement` · *Geltung:* Deterministische Abbildung aus einem Gruppencode auf ein vorgegebenes Ziel. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die erreichbare Genauigkeit und ein konkreter Lernerfolg sind verschiedene Größen.

**KM-797 · LAW · Kontrolle gleicher Häufigkeiten**

> Eine Permutation zwischen Wörtern gleicher Häufigkeit erhält jede Summe über Gruppencode und Häufigkeit.

*Lean:* `Research.CategoryMemory.matched_shuffle` · *Geltung:* Endliche Wortmenge und eine Permutation innerhalb der Häufigkeitsklassen. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erklärt den Erhalt der Gruppenbesetzung und der Zahl der Wortvorkommen.

**KM-798 · LAW · Grenze der Gruppierung**

> Die Summe der Längen aller Gruppenprofile ist höchstens die Summe der Längen der einzelnen Wortprofile.

*Lean:* `Research.CategoryMemory.ceiling` · *Geltung:* Reelle Skalarprodukträume, endliche Summen über Wörter und Kategorien. Der Nullvektor erhält Richtung null. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Diese Obergrenze hängt allein von den Eingängen ab.

**KM-799 · IMP · Optimale Gruppierung kann ein Ziel zerstören**

> Zwei gleiche Profile können in derselben Gruppe den größtmöglichen Wert erreichen, obwohl ihr unterschiedliches Ziel daraus nicht lesbar ist.

*Lean:* `Research.CategoryMemory.maximal_collision` · *Geltung:* Deterministische Abbildung aus einem Gruppencode auf ein vorgegebenes Ziel. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der interne Zielwert allein belegt keine aufgabenrelevante Abstraktion.

**KM-800 · LAW · Lernstärke aus früherer Nutzung**

> Jede endliche Zahl früherer Nutzungen ergibt eine positive Lernstärke von höchstens eins.

*Lean:* `Research.ContinualReader.gain_bounds` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Häufige Eingänge bleiben korrigierbar.

**KM-801 · LAW · Nutzung und Lernstärke**

> Bei höherem Zähler ist der lokale Faktor strikt kleiner.

*Lean:* `Research.ContinualReader.gain_order` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zählregel führt eine Ordnung der Änderbarkeit ein.

**KM-802 · LAW · Vorzeichen der gewichteten Quadratsumme**

> Nichtnegative Faktoren ergeben eine nichtnegative gewichtete Quadratsumme der Differenz.

*Lean:* `Research.ContinualReader.room_nonneg` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Nenner der lokalen Regel kann null werden.

**KM-803 · LAW · Vergleich mit der direkten Korrektur**

> Bei Faktoren bis eins übersteigt die gewichtete Quadratsumme die ungewichtete nicht.

*Lean:* `Research.ContinualReader.room_limit` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Kappung kann früher wirksam werden.

**KM-804 · LAW · Vollständig blockierte Differenz**

> Bei nichtnegativen Faktoren verschwindet die gewichtete Quadratsumme genau dann, wenn jede von null verschiedene Differenzkomponente gesperrt ist.

*Lean:* `Research.ContinualReader.blocked_iff` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kennzeichnet unauflösbare Konflikte der starren Kontrolle.

**KM-805 · LAW · Begrenzte Schrittweite**

> Bei nichtnegativen Faktoren und nichtnegativer Lücke liegt der gemeinsame Multiplikator zwischen null und eins.

*Lean:* `Research.ContinualReader.local_bounded` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schließt auch die vollständige Sperre ein.

**KM-806 · LAW · Erreichbarer Abstand**

> Bei nichtnegativer Lücke und Kapazität ergibt der gekappte Faktor mal Kapazität das Minimum beider Größen.

*Lean:* `Research.ContinualReader.capped_distance` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bestimmt den Fortschritt einschließlich des Nullfalls.

**KM-807 · LAW · Lokale Änderung des Abstands**

> Bei nichtnegativen Faktoren und nichtnegativer Lücke steigt der Abstand um das Minimum aus Lücke und gewichteter Quadratsumme.

*Lean:* `Research.ContinualReader.local_distance` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Lerner kann einen Teil der Korrektur offenlassen.

**KM-808 · LAW · Schließen der Lücke**

> Bei nichtnegativen Faktoren und nichtnegativer Lücke wird die volle Lücke genau dann geschlossen, wenn sie die gewichtete Quadratsumme nicht übersteigt.

*Lean:* `Research.ContinualReader.sufficient_room` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Diese Aussage betrifft den aktuellen Konkurrenten.

**KM-809 · LAW · Ausbleibender Schritt**

> Bei verschwindender gewichteter Quadratsumme bleibt der Zustand unverändert.

*Lean:* `Research.ContinualReader.no_direction` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bestimmt den Grenzfall der Sperre.

**KM-810 · LAW · Gleichförmige Kontrolle**

> Die gleichförmige Regel erhöht den Abstand bei nichtnegativer Lücke um das Minimum aus Lücke und gewichteter Quadratsumme.

*Lean:* `Research.ContinualReader.flat_distance` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Legt den Vergleichsschritt fest.

**KM-811 · LAW · Gleicher Fortschritt auf der neuen Aufgabe**

> Bei nichtnegativen Faktoren und nichtnegativer Lücke liefern lokale und gleichförmige Regel aus demselben Zustand denselben neuen Abstand.

*Lean:* `Research.ContinualReader.equal_progress` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Trennt die Verteilung der Änderung von ihrem unmittelbaren Erfolg.

**KM-812 · LAW · Einfluss auf eine frühere Antwort**

> Die Änderung einer linearen Messung ist das Produkt aus Schrittweite und Projektion der gewichteten Differenz auf die Messung.

*Lean:* `Research.ContinualReader.old_reading` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Liefert eine prüfbare Größe für Interferenz.

**KM-813 · LAW · Vorzeichen des Übertrags**

> Bei positiver Schrittweite sinkt eine alte Messung genau bei negativer Projektion der gewichteten Differenz.

*Lean:* `Research.ContinualReader.cross_effect` · *Geltung:* Endlich viele Kontakte, rationale Arithmetik und eine feste Differenz zwischen Ziel und Konkurrent. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch lokale Plastik kann altes Wissen beschädigen.

**KM-814 · LAW · Kosten der Vornutzung**

> Bei k früheren Nutzungen kostet die gleiche quadratische Änderung das k+1-Fache.

*Lean:* `Research.ContinualReader.count_price` · *Geltung:* Endliche rationale Vektoren mit quadratischen Kosten je Kontakt, geteilt durch den lokalen Faktor. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zählregel bestimmt eine konkrete Gewichtung.

**KM-815 · LAW · Vorzeichen der Kosten**

> Bei positiven Faktoren sind die gewichteten quadratischen Kosten nichtnegativ.

*Lean:* `Research.ContinualReader.cost_nonneg` · *Geltung:* Endliche rationale Vektoren mit quadratischen Kosten je Kontakt, geteilt durch den lokalen Faktor. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Grundlage des Vergleichs zulässiger Änderungen.

**KM-816 · LAW · Kostenlose Änderung**

> Bei positiven Faktoren sind die Kosten genau dann null, wenn jede Komponente verschwindet.

*Lean:* `Research.ContinualReader.cost_zero_iff` · *Geltung:* Endliche rationale Vektoren mit quadratischen Kosten je Kontakt, geteilt durch den lokalen Faktor. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unterscheidet strikte und schwache Minimalität.

**KM-817 · LAW · Zerlegung der Kosten**

> Bei positiven Faktoren lassen sich Kosten in Restkosten, Projektion und quadratischen Anteil des lokalen Schritts zerlegen.

*Lean:* `Research.ContinualReader.weighted_identity` · *Geltung:* Endliche rationale Vektoren mit quadratischen Kosten je Kontakt, geteilt durch den lokalen Faktor. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ermöglicht den Vergleich mit beliebigen anderen Änderungen.

**KM-818 · LAW · Kosten eines gerichteten Schritts**

> Bei positiven Faktoren betragen die Kosten eines gerichteten Schritts das Quadrat der Schrittweite mal gewichteter Quadratsumme.

*Lean:* `Research.ContinualReader.cost_move` · *Geltung:* Endliche rationale Vektoren mit quadratischen Kosten je Kontakt, geteilt durch den lokalen Faktor. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bestimmt die Kosten der gewählten Richtung.

**KM-819 · LAW · Günstigste Korrektur bei vorgegebenem Fortschritt**

> Bei positiven Faktoren und nichtnegativer Lücke kostet jede mindestens ebenso wirksame Änderung mindestens die Kosten des lokalen Schritts zuzüglich der Kosten ihrer Differenz.

*Lean:* `Research.ContinualReader.least_cost` · *Geltung:* Endliche rationale Vektoren mit quadratischen Kosten je Kontakt, geteilt durch den lokalen Faktor. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die Regel für dieses Kostenmaß.

**KM-820 · LAW · Eindeutigkeit der günstigsten Korrektur**

> Bei positiven Faktoren und nichtnegativer Lücke muss jede mindestens ebenso wirksame und höchstens gleich teure Änderung der lokalen Korrektur entsprechen.

*Lean:* `Research.ContinualReader.unique_move` · *Geltung:* Endliche rationale Vektoren mit quadratischen Kosten je Kontakt, geteilt durch den lokalen Faktor. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Optimierung gilt für einen einzelnen Abstand.

**KM-821 · SUF · Verschwindende Projektion auf geschützte Eingänge**

> Ist jede aktive Komponente einer Messung gesperrt, ist ihre Projektion auf jede gewichtete Differenz null.

*Lean:* `Research.ContinualReader.guarded_projection` · *Geltung:* Rationale Kontakte mit festen Eingängen und Faktoren über einen Lernabschnitt. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbindet Adressschutz und Antwortschutz.

**KM-822 · SUF · Schutz eines einzelnen Abrufs**

> Sind alle aktiven Komponenten gesperrt, bleibt die lineare Messung bei einem Schritt erhalten.

*Lean:* `Research.ContinualReader.guarded_step` · *Geltung:* Rationale Kontakte mit festen Eingängen und Faktoren über einen Lernabschnitt. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Prüft die Wirkung der Sperre.

**KM-823 · LAW · Notwendigkeit des vollständigen Schutzes**

> Bei nichtnegativen Faktoren ist eine Messung genau dann unter allen Differenzen und nichtnegativen Lücken invariant, wenn alle aktiven Komponenten gesperrt sind.

*Lean:* `Research.ContinualReader.universal_guard` · *Geltung:* Rationale Kontakte mit festen Eingängen und Faktoren über einen Lernabschnitt. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Notwendigkeit gilt für freie Differenzen im Modell.

**KM-824 · SUF · Schutz über eine Lernfolge**

> Eine auf gesperrte Komponenten beschränkte Messung bleibt entlang jeder endlichen Korrekturfolge erhalten.

*Lean:* `Research.ContinualReader.guarded_stream` · *Geltung:* Rationale Kontakte mit festen Eingängen und Faktoren über einen Lernabschnitt. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schließt mehrere Durchgänge ein.

**KM-825 · SUF · Schutz beim Mitteln**

> Eine geschützte Messung bleibt bei beliebigen Mischungen von Lernständen mit Koeffizientensumme eins erhalten.

*Lean:* `Research.ContinualReader.guarded_mixture` · *Geltung:* Rationale Kontakte mit festen Eingängen und Faktoren über einen Lernabschnitt. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erfasst die Veröffentlichung eines zeitlichen Mittels.

**KM-826 · SUF · Schutz der vollständigen Antwort**

> Sind alle Messungen der ersten Stufe und die Pfadmessungen zur gewählten Absicht geschützt, bleibt die deterministisch gelesene Antwort nach beiden Lernfolgen erhalten.

*Lean:* `Research.ContinualReader.two_stage_reading` · *Geltung:* Rationale Kontakte mit festen Eingängen und Faktoren über einen Lernabschnitt. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Eingang beider Stufen muss fest bleiben.

**KM-827 · IMP · Unvereinbare Richtungen**

> Bei positiver Lücke, nichtnegativen Faktoren und positiver gewichteter Quadratsumme sinkt der Abstand in exakt entgegengesetzter Richtung.

*Lean:* `Research.ContinualReader.competing_directions` · *Geltung:* Rationales Modell einer einzelnen Korrektur. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Widersprüchliche Erfahrungen können sich beeinträchtigen.

**KM-828 · IMP · Verschiedene Folgen gleichen Fortschritts**

> Schon in zwei Dimensionen können lokale und gleichförmige Regel bei gleichem neuen Abstand auf zwei früheren Messungen in entgegengesetzter Reihenfolge liegen.

*Lean:* `Research.ContinualReader.unequal_old_effect` · *Geltung:* Rationales Modell einer einzelnen Korrektur. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleiche Fortschritte garantieren keinen gleich guten Erhalt.

**KM-829 · IMP · Grenze des Schutzes bei geänderter Kodierung**

> Zwei Eingänge können zunächst gleich gelesen werden und nach einer Korrektur auseinanderfallen, obwohl der erste vollständig geschützt ist.

*Lean:* `Research.ContinualReader.changed_input_counterexample` · *Geltung:* Rationales Modell einer einzelnen Korrektur. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Neue Merkmale können die Sperre alter Adressen umgehen.

**KM-830 · LAW · Nichtnegative Hemmspur**

> Nichtnegative Dämpfung erhält nichtnegative Spuren.

*Lean:* `Research.ResponseMemory.trace_nonneg` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine belegte Adresse erhält durch die Hemmung keinen Bonus.

**KM-831 · LAW · Ruhende Adresse**

> Eine noch nicht ausgewählte Adresse hat Spur null.

*Lean:* `Research.ResponseMemory.trace_fresh` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unbenutzte Stellen bleiben frei.

**KM-832 · LAW · Untergrenze nach einer Wahl**

> Für r zwischen null und eins ist jede belegte Spur mindestens r hoch Verlaufslänge.

*Lean:* `Research.ResponseMemory.trace_visit` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die älteste Wahl bestimmt die schwächste garantierte Hemmung.

**KM-833 · LAW · Spur als Belegungszeichen**

> Für positives r bis eins erkennt eine positive Spur exakt die schon benutzten Adressen.

*Lean:* `Research.ResponseMemory.trace_pos_iff` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* In exakter Rechnung kann die Spur ein Belegungsbit ersetzen.

**KM-834 · LAW · Älteste einmalige Wahl**

> Steht eine Adresse genau einmal am ältesten Platz, ist die Potenzschranke exakt.

*Lean:* `Research.ResponseMemory.trace_oldest` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke lässt sich durch einen Verlauf erreichen.

**KM-835 · LAW · Unveränderte freie Auswahl**

> Auf einer freien Adresse stimmt der gehemmte Wert mit dem Antrieb überein.

*Lean:* `Research.ResponseMemory.fresh_score` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Hemmung erhält die Ordnung der übrigen Adressen.

**KM-836 · LAW · Obergrenze alter Kandidaten**

> Nach höchstens n Schritten liegt der Wert einer früheren Wahl höchstens bei 1+e−g·rⁿ für nichtnegative Verstärkung g und 0≤r≤1.

*Lean:* `Research.ResponseMemory.visited_score_le` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Vergleich funktioniert bei neu berechneten Antrieben.

**KM-837 · SUF · Strikte Trennung der Kandidaten**

> Übersteigt die Mindesthemmung die gesamte Antriebsspanne, schlägt jede freie Adresse jede belegte.

*Lean:* `Research.ResponseMemory.separation` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine gemeinsame Skala reicht zur sicheren Hemmung.

**KM-838 · LAW · Übereinstimmung mit Ausschluss**

> Bei strikter Trennung und mindestens einer freien Adresse sind genau die freien Maxima Gewinner.

*Lean:* `Research.ResponseMemory.winner_iff` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Wirkung der langen Spur lässt sich mit einer Ausschlussliste vergleichen.

**KM-839 · SUF · Sichere Hemmung**

> Bei 0≤r≤1 und g≥0 verhindert g·rⁿ>1+2e bis zur Verlaufslänge n jede Wiederwahl.

*Lean:* `Research.ResponseMemory.safe_of_gap` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine zeitlich begrenzte Sperre genügt.

**KM-840 · LAW · Zulässige Spitzenlast**

> Ein oberer Extremwert an einer Adresse und untere Extremwerte sonst sind für e≥0 zulässig.

*Lean:* `Research.ResponseMemory.peak_bounded` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Gegenprobe bleibt innerhalb des Antriebsbereichs.

**KM-841 · LAW · Rückkehr zur ältesten Adresse**

> Liegt die Hemmung nach m+1 Schritten höchstens bei der Antriebsspanne, kann die älteste Adresse wieder gewinnen.

*Lean:* `Research.ResponseMemory.peak_winner` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schwache Hemmung kann Werte wiederholen.

**KM-842 · NEC · Notwendige Mindesthemmung**

> Bei n>0 und nichtnegativen Parametern verlangt universelle Sicherheit eine strikt größere Hemmung als die Antriebsspanne.

*Lean:* `Research.ResponseMemory.gap_necessary` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Für beliebige Antriebe ist die Reserve erforderlich.

**KM-843 · LAW · Scharfe Bedingung für die Wahl**

> Bei n>0, 0≤r≤1 und g,e≥0 ist Sicherheit für alle zulässigen Antriebe und Gleichstände äquivalent zu g·rⁿ>1+2e.

*Lean:* `Research.ResponseMemory.safe_iff` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Weglaufen der Spur ist von der Zahl der vorgeschalteten Kontakte zu trennen.

**KM-844 · IMP · Gleichstand am Rand**

> Bei exakter Gleichheit von Hemmung und Antriebsspanne ist eine Wiederwahl für n>0 und nichtnegative Parameter möglich.

*Lean:* `Research.ResponseMemory.tie_unsafe` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Auflösung gleicher Werte kann an der Grenze entscheiden.

**KM-845 · LAW · Verkürzung einer sicheren Ausgabe**

> Sicherheit bis n schließt jeden kürzeren Verlauf ein.

*Lean:* `Research.ResponseMemory.safe_shorter` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kurze Antworten erben die Garantie.

**KM-846 · LAW · Erste Wahl**

> Bei leerem Verlauf ist jede Wahl frei.

*Lean:* `Research.ResponseMemory.safe_zero` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die erste Angabe erfordert keine Hemmung.

**KM-847 · SUF · Monotonie der Sicherheit**

> Bei nichtnegativen Ausgangsparametern erhält stärkerer Rückhalt bis eins mit größerer Verstärkung und kleinerem Fehler die Sicherheit.

*Lean:* `Research.ResponseMemory.safe_stronger` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Reserve lässt sich auf andere Parameter übertragen.

**KM-848 · LAW · Neun Angaben mit Spielraum**

> Für r≥15/16 übertrifft 2·r⁸ die Spanne 1,18.

*Lean:* `Research.ResponseMemory.long_gap` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die gemessenen Antriebe können kleine Abweichungen enthalten.

**KM-849 · LAW · Grenze des Referenzwerts**

> Bei r=15/16, g=2 und e=0 sind zehn frühere Wahlen sicher und elf nicht universell sicher.

*Lean:* `Research.ResponseMemory.ideal_boundary` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Selbst ohne Rundung ist der Horizont endlich.

**KM-850 · IMP · Zu kurzer Rückhalt**

> Bei 0≤r≤5/8, g=2 und e=0 ist nach zwei früheren Wahlen eine Wiederwahl möglich.

*Lean:* `Research.ResponseMemory.short_unsafe` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine kurze Spur garantiert keine dritte verschiedene Wahl.

**KM-851 · SUF · Freie Stelle vor dem Ende**

> In einem endlichen Vorrat existiert vor Erreichen seiner Größe eine freie Adresse.

*Lean:* `Research.ResponseMemory.free_address` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Jeder reguläre Schritt hat einen freien Konkurrenten.

**KM-852 · SUF · Keine Wiederholung im Lauf**

> Ein Lauf innerhalb der Kapazität und des sicheren Horizonts hat paarweise verschiedene Adressen.

*Lean:* `Research.ResponseMemory.run_nodup` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Einzelschrittgarantie trägt durch eine Folge wechselnder Antriebe.

**KM-853 · SUF · Erschöpfung ohne Lücken**

> Eine duplikatfreie Folge in Länge des Vorrats deckt alle Adressen ab.

*Lean:* `Research.ResponseMemory.full_set` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zahl der Schritte genügt als Abbruchkriterium.

**KM-854 · SUF · Vollständiger Lauf**

> Ein voller Lauf innerhalb der Hemmgrenze besucht jede Adresse genau einmal.

*Lean:* `Research.ResponseMemory.run_complete` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Hemmung sichert Vollständigkeit bei vorgegebener Länge.

**KM-855 · LAW · Vergleich aller vollständigen Anordnungen**

> Der sichere volle Lauf ist eine Permutation jeder vollständigen duplikatfreien Adressliste.

*Lean:* `Research.ResponseMemory.run_perm` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Man kann die Reihenfolge unabhängig von der Abdeckung benoten.

**KM-856 · LAW · Kopie mit Mehrfachwerten**

> Abbildung des sicheren Laufs in Ausgabereihenfolge erhält die Multimenge der Werte, auch bei gleicher Beschriftung.

*Lean:* `Research.ResponseMemory.copy_perm` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleiche Zeichenfolgen an zwei Adressen bleiben zwei Vorkommen.

**KM-857 · SUF · Vollständige Ausgabe bis neun**

> Bei 15/16≤r≤1, g=2 und Antrieben in [−0,09,1,09] besucht ein voller Lauf bis neun Adressen jede genau einmal.

*Lean:* `Research.ResponseMemory.response_nine` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Hieran lassen sich die gemessenen Wahlen prüfen.

**KM-858 · IMP · Zu viele Ausgabeschritte**

> Bei mehr Schritten als Adressen ist eine Wiederholung unvermeidlich.

*Lean:* `Research.ResponseMemory.past_capacity` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Hemmung garantiert keinen autonomen Stopp.

**KM-859 · IMP · Offene Zuordnung der Rollen**

> Zwei Permutationen derselben Adressen können unterschiedliche Folgen zweier verschiedener Werte ergeben.

*Lean:* `Research.ResponseMemory.role_ambiguity` · *Geltung:* Rationales Auswahlmodell mit begrenzten Antrieben und einer Hemmspur je Adresse. · *Annahmen:* — · *Ziele:* G7 Rekombination, G8 Selektives Arbeitsgedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vollständiges Kopieren sichert keine richtige Zuordnung im Satz.

**KM-860 · LAW · Wechsel der Präferenz**

> Der Vorsprung einer Bindung vor der Vertauschung ist die Differenz der beiden zeilenweisen Wertdifferenzen.

*Lean:* `Research.EventMemory.cross_diff` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wir messen, wie sich die Vorliebe für einen Ausschnitt mit der Frage ändert.

**KM-861 · LAW · Umgekehrte Fragen**

> Tauschen der beiden Fragen kehrt das Vorzeichen des Vorsprungs um.

*Lean:* `Research.EventMemory.cross_flip` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Test beider Richtungen enthält nur einen unabhängigen Vergleich.

**KM-862 · LAW · Invarianz gegen Zeilen- und Spaltenwerte**

> Additive Einzelbeiträge je Frage und je Antwort ändern den Vorsprung nicht.

*Lean:* `Research.EventMemory.cross_offset` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein häufiges Wort kann allein keine Rollenbindung erklären.

**KM-863 · LAW · Additive Beiträge**

> Eine Summe aus Fragewert und Antwortwert gibt jeder Paarung denselben Wert.

*Lean:* `Research.EventMemory.additive_zero` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Getrennte Bewertungen genügen für die eindeutige Paarung nicht.

**KM-864 · LAW · Erkennen additiver Tafeln**

> Mit einer Referenzzeile und einer Referenzspalte ist Additivität äquivalent zum Verschwinden aller darauf bezogenen Vorsprünge.

*Lean:* `Research.EventMemory.additive_iff` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein fester Bezugspunkt genügt zum Prüfen auf Wechselwirkung.

**KM-865 · LAW · Gleicher Zugangsweg**

> Bei identischer Weiterleitung und einem additiven Fragebeitrag ist der Vorsprung null.

*Lean:* `Research.EventMemory.same_gate` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verlorene Information lässt sich an der Tafel erkennen.

**KM-866 · NEC · Notwendige Unterscheidung beim Zugriff**

> Ein positiver Vorsprung bei ausschließlicher Vermittlung durch den Zugang setzt zwei verschiedene Zugänge voraus.

*Lean:* `Research.EventMemory.gate_necessary` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontext muss bis zur Wahl wirksam bleiben.

**KM-867 · IMP · Zusammenfallende Lesesignale**

> Ein deterministischer Leser kann aus demselben Signal keine zwei verschiedenen Sollantworten zugleich gewinnen.

*Lean:* `Research.EventMemory.fixed_readout` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehr Speicher hinter einer unveränderten Engstelle löst den Konflikt nicht.

**KM-868 · SUF · Zwei sichere Einzelwahlen**

> Zwei strikte Einzelpräferenzen zugunsten der richtigen Antworten ergeben einen positiven Paarvorsprung.

*Lean:* `Research.EventMemory.both_strict` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Sichere Auswahl überträgt sich auf die Zuordnung.

**KM-869 · IMP · Zuordnung ohne Einzelabruf**

> Ein positiver Paarvorsprung ist mit derselben strikten Einzelpräferenz in beiden Fragen vereinbar.

*Lean:* `Research.EventMemory.contrast_weaker` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zuordnungsprobe ersetzt keine freie Antwortsuche.

**KM-870 · LAW · Empfindlichkeit des Paarvorsprungs**

> Eine Änderung um höchstens e je Eintrag ändert den Vorsprung um höchstens 4e.

*Lean:* `Research.EventMemory.cross_lipschitz` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Fehlerspielraum muss vier Einträge abdecken.

**KM-871 · SUF · Stabile Paarung**

> Ein Vorsprung über 4e bleibt unter Änderungen bis e je Eintrag positiv.

*Lean:* `Research.EventMemory.robust_pair` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein großer Abstand schützt die Zuordnung.

**KM-872 · NEC · Entfernung von der Additivität**

> Der maximale Fehler jeder additiven Näherung ist mindestens ein Viertel des Betrags jedes Paarvorsprungs.

*Lean:* `Research.EventMemory.distance_lower` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schon ein Teil der Tafel kann eine additive Erklärung ausschließen.

**KM-873 · LAW · Zulässige Gegenstörung**

> Für nichtnegatives e bleiben die gleichzeitige Senkung der Diagonale und Anhebung der übrigen Einträge um e im Fehlerbudget.

*Lean:* `Research.EventMemory.harder_near` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Belastungsprobe ist zulässig.

**KM-874 · LAW · Verlust beim Tausch**

> Bei verschiedenen Indizes sinkt der Vorsprung unter der Gegenstörung um genau 4e.

*Lean:* `Research.EventMemory.harder_cross` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Faktor vier ist erreichbar.

**KM-875 · LAW · Scharfe Paargrenze**

> Für zwei verschiedene Indizes und e ab null ist die Bindung genau dann gegen alle Änderungen bis e strikt robust, wenn ihr Vorsprung 4e übersteigt.

*Lean:* `Research.EventMemory.robust_pair_iff` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Gleichstand ist bereits ein Verlust der Garantie.

**KM-876 · LAW · Additive Projektion eines Viererblocks**

> Verschieben der Diagonale und Gegendiagonale um je ein vorzeichenbehaftetes Viertel des Vorsprungs erzeugt eine additive Tafel.

*Lean:* `Research.EventMemory.flat_additive` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Wechselwirkungsanteil kann gezielt entfernt werden.

**KM-877 · LAW · Fehler der Projektion**

> Die Verschiebung der vier Werte ist durch ein Viertel des absoluten Vorsprungs beschränkt.

*Lean:* `Research.EventMemory.flat_bound` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Konstruktion erreicht das geforderte Fehlerbudget.

**KM-878 · LAW · Beste additive Näherung**

> Eine additive Näherung einer 2×2-Tafel mit maximalem Fehler e existiert genau ab einem Viertel des absoluten Vorsprungs.

*Lean:* `Research.EventMemory.best_approximation` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Abstand misst die kleinste nötige Änderung für eine additive Erklärung.

**KM-879 · LAW · Überlagerte Einflüsse**

> Die Paarvorsprünge zweier Tafeln addieren sich bei deren Addition.

*Lean:* `Research.EventMemory.score_interaction` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gegenläufige Hinweise können einander aufheben.

**KM-880 · LAW · Multiplikative Bindung**

> Der Vorsprung beim Produkt aus Fragewert und Antwortwert ist das Produkt der jeweiligen Unterschiede.

*Lean:* `Research.EventMemory.product_interaction` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein multiplikativer Zugang kann beide Signale verbinden.

**KM-881 · LAW · Wirksame Faktoren**

> Beim Produkt entsteht genau dann ein von null verschiedener Vorsprung, wenn beide Faktoren zwischen ihren beiden Werten unterscheiden.

*Lean:* `Research.EventMemory.product_sensitive` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein konstanter Faktor genügt nicht.

**KM-882 · LAW · Vergleich mit der Ausgangsordnung**

> Der Abstand einer Zuordnung zu sich selbst ist null.

*Lean:* `Research.EventMemory.margin_zero` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nur echte Umordnungen fordern eine strikte Trennung.

**KM-883 · LAW · Gleichstand aller Zuordnungen**

> Auf einer endlichen additiven Tafel erreichen sämtliche Permutationen dieselbe Summe.

*Lean:* `Research.EventMemory.additive_tie` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Grenze getrennter Beiträge gilt für beliebig viele Rollen.

**KM-884 · LAW · Ungünstigste Zuordnungsmarge**

> Der gleichzeitige Eingriff senkt den Abstand zu jeder Permutation um 2e je bewegter Zeile.

*Lean:* `Research.EventMemory.worst_margin` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein gemeinsamer Eingriff prüft alle Konkurrenten.

**KM-885 · LAW · Schranke je geänderter Zeile**

> Bei Eintragsfehlern bis e sinkt der Abstand höchstens um 2e je bewegter Zeile.

*Lean:* `Research.EventMemory.margin_bound` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleich gebliebene Zuordnungen tragen keinen Fehler bei.

**KM-886 · LAW · Robustheit aller Zuordnungen**

> Für e ab null ist der strikte Sieg gegen jede echte Permutation unter allen zulässigen Änderungen äquivalent zum Überschreiten von 2e je bewegter Zeile bei jedem Vergleich.

*Lean:* `Research.EventMemory.robust_matching` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Nachweis kann auf der ursprünglichen Tafel geführt werden.

**KM-887 · SUF · Strikte Einzelabrufe**

> Eine strikt höchste Diagonale in jeder Zeile sichert den eindeutigen Sieg gegenüber jeder anderen Zuordnung.

*Lean:* `Research.EventMemory.strict_rows` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Einzelentscheidungen können den Gesamtvergleich absichern.

**KM-888 · LAW · Erfolgreiche Einzeltausche im Dreierbeispiel**

> Im konstruierten Dreierblock ist jeder paarweise Vorsprung positiv.

*Lean:* `Research.EventMemory.pairs_positive` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Konstruktion besteht alle Zweiertests.

**KM-889 · IMP · Gewinn einer Dreierrotation**

> Trotz aller positiven Paarvorsprünge gewinnt die Rotation im Dreierblock mit drei Punkten Abstand.

*Lean:* `Research.EventMemory.cycle_better` · *Geltung:* Rationale Bewertungen von Frage und Antwort, bei Permutationen endlich viele paarweise zugeordnete Indizes. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Paarprüfungen reichen für drei Rollen nicht aus.

**KM-890 · LAW · Weniger Wechsel bei höherer Grenze**

> Eine höhere Schwelle kann die Menge geänderter Fälle nur verkleinern.

*Lean:* `Research.RevisionMemory.moved_antitone` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehr Zurückhaltung ermöglicht keine neuen Wechsel.

**KM-891 · LAW · Endliches Prüfraster**

> Jede nichtnegative Schwelle ergibt dieselben Änderungen wie null oder ein beobachteter nichtnegativer Vorsprung.

*Lean:* `Research.RevisionMemory.finite_sweep` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Suche über Messergebnisse deckt alle Wechselmengen ab.

**KM-892 · LAW · Erreichbares Optimum**

> Jeder ganzzahlige Nutzen einer Änderungsmenge erreicht sein Maximum im endlichen Prüfraster.

*Lean:* `Research.RevisionMemory.best_sweep` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die genaue Kalibrierung braucht keine gerundeten Rasterpunkte.

**KM-893 · LAW · Untergrenze der Schutzschwelle**

> Das Maximum aus null und den schädlichen Vorsprüngen ist nichtnegativ.

*Lean:* `Research.RevisionMemory.guard_nonneg` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch ohne Schäden ist die Schwelle definiert.

**KM-894 · LAW · Charakterisierung der Schutzschwelle**

> Die Schutzschwelle liegt genau dann unter oder auf t, wenn t nichtnegativ ist und jeden schädlichen Vorsprung abdeckt.

*Lean:* `Research.RevisionMemory.guard_iff` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das größte Risiko setzt eine gemeinsame Grenze.

**KM-895 · SUF · Erhalt der geschützten Antworten**

> Bei der Schutzschwelle wechselt kein schädlicher Fall.

*Lean:* `Research.RevisionMemory.guard_preserves` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei bekannter Schädlichkeit genügt die schwache obere Schranke.

**KM-896 · LAW · Maximale schadensfreie Änderung**

> Jede nichtnegative Schwelle ohne Schäden ändert höchstens eine Teilmenge der Fälle der Schutzschwelle.

*Lean:* `Research.RevisionMemory.maximal_safe_revision` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die beste schadensfreie Reichweite ist für eine feste Liste bestimmbar.

**KM-897 · LAW · Trennbarkeit der Korrekturen**

> Alle hilfreichen und keine schädlichen Wechsel sind genau dann gemeinsam möglich, wenn jeder hilfreiche Vorsprung über der Schutzschwelle liegt.

*Lean:* `Research.RevisionMemory.all_repairs_iff` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Reihenfolge entscheidet, welche Fehler sich zugleich beheben lassen.

**KM-898 · IMP · Schaden mit mindestens gleichem Vorsprung**

> Eine Schwelle kann einen schwächeren oder gleich starken Gewinn nicht freigeben und den stärkeren Schaden verhindern.

*Lean:* `Research.RevisionMemory.interference` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Manche Konflikte verlangen bessere Eingangssignale.

**KM-899 · LAW · Beibehalten bei Gleichstand**

> Die erste Wahl bleibt genau dann maximal, wenn ihr kein anderer Wert um mehr als die Wechselkosten voraus ist.

*Lean:* `Research.RevisionMemory.hold_iff` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Erweiterung darf die erste Antwort bei Gleichstand erhalten.

**KM-900 · LAW · Eindeutiger neuer Sieger**

> Eine andere Stelle siegt strikt genau bei hinreichendem Vorsprung vor der ersten und striktem Sieg gegen alle weiteren Stellen.

*Lean:* `Research.RevisionMemory.switch_iff` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nur der Vergleich mit der ersten Wahl erhält einen Zuschlag.

**KM-901 · LAW · Kosten und Fehlerbudget**

> Der feste Zuschlag zur ersten Stelle ändert ein gleichmäßiges Fehlerbudget nicht.

*Lean:* `Research.RevisionMemory.toll_near` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Störung kann vor dem Zuschlag gemessen werden.

**KM-902 · LAW · Zulässige Gegenprobe**

> Senkung eines Kandidaten und Erhöhung aller anderen um das nichtnegative Fehlerbudget sind zulässig.

*Lean:* `Research.RevisionMemory.adverse_near` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine gemeinsame Störung genügt als Belastungsprobe.

**KM-903 · LAW · Erreichbarer Abstandsverlust**

> Gegen jeden anderen Kandidaten sinkt der Abstand unter der Gegenprobe genau um das doppelte Fehlerbudget.

*Lean:* `Research.RevisionMemory.worst_diff` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Gegenprobe erreicht alle paarweisen Grenzen zugleich.

**KM-904 · LAW · Beschränkter Abstandsverlust**

> Eine Änderung bis e pro Kandidat verringert einen Unterschied um höchstens 2e.

*Lean:* `Research.RevisionMemory.diff_lower` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Budget ist pro Bewertung zu interpretieren.

**KM-905 · LAW · Robuster strikter Wechsel**

> Ein Kandidat gewinnt nach jeder zulässigen Störung strikt genau dann, wenn jeder angepasste Abstand größer als das doppelte Fehlerbudget ist.

*Lean:* `Research.RevisionMemory.robust_switch` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Garantie verlangt die Prüfung aller Alternativen.

**KM-906 · LAW · Robustes Beibehalten**

> Die alte Antwort bleibt unter jeder Störung maximal genau dann, wenn jeder Vorsprung zuzüglich des doppelten Fehlerbudgets höchstens die Schwelle erreicht.

*Lean:* `Research.RevisionMemory.robust_keep` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei der alten Antwort genügt Gleichheit.

**KM-907 · IMP · Wechsel an der Grenze**

> Ein Vorsprung genau in Höhe der Wechselkosten erlaubt keinen strikten Sieg der neuen Stelle.

*Lean:* `Research.RevisionMemory.tied_old` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleichstände brauchen eine festgelegte Auflösung.

**KM-908 · IMP · Gleichstand zweier Alternativen**

> Bei drei Werten kann die erste Wahl unterliegen, ohne dass eine der beiden anderen strikt gewinnt.

*Lean:* `Research.RevisionMemory.tied_new` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine gewählte Alternative muss nicht eindeutig sein.

**KM-909 · LAW · Monotonie der Annahme**

> Eine höhere Mindestbewertung verkleinert die Menge zugelassener Fälle oder lässt sie unverändert.

*Lean:* `Research.RevisionMemory.accept_antitone` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Höhere Mindestwerte senken die Ausgabezahl.

**KM-910 · LAW · Kritischer Wert einer Quote**

> Beim k-größten Wert sind genau die Schwellen bis einschließlich dieses Werts mit der Mindestzahl k vereinbar.

*Lean:* `Research.RevisionMemory.quota_iff` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleiche Werte werden zusammen angenommen.

**KM-911 · LAW · Eindeutigkeit der Quotenschwelle**

> Zwei Werte, die die kritische Zählbedingung derselben Quote erfüllen, sind gleich.

*Lean:* `Research.RevisionMemory.critical_unique` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Quote bestimmt den Grenzwert auch bei Gleichständen.

**KM-912 · LAW · Minimale Zahl unbelegter Ausgaben**

> Die kritische Quote lässt aus jedem weiteren Bestand nur eine Teilmenge der von jeder zulässigen Schwelle freigegebenen Fälle zu.

*Lean:* `Research.RevisionMemory.fewest_unsupported` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei fester Bewertung ist die beste Zurückweisung unter der Abdeckungsvorgabe erreichbar.

**KM-913 · LAW · Ganzzahlige Dreiviertelquote**

> Das Aufrunden von drei Vierteln von n ist äquivalent zur Prüfung von 4m mindestens 3n.

*Lean:* `Research.RevisionMemory.ceiling_three_quarters` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Anzahl lässt sich ohne Fließkommazahlen prüfen.

**KM-914 · LAW · Ranggrenze der Ablehnung**

> Hat jeder abgelehnte Fall mindestens k strikt bessere Fälle in einer endlichen Menge, bleiben mindestens k Fälle außerhalb der abgelehnten Teilmenge.

*Lean:* `Research.RevisionMemory.rank_budget` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ranggleichheiten benötigen keine Zufallsentscheidung.

**KM-915 · LAW · Auslassen einer Beobachtung**

> Werden nach jedem Auslassen mindestens k der übrigen Fälle zugelassen, werden unter allen ausgelassenen Fällen höchstens n minus k abgelehnt.

*Lean:* `Research.RevisionMemory.leave_one_out` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die gemeinsame Bewertungsfunktion muss unverändert bleiben.

**KM-916 · SUF · Korrigierte Dreiviertelquote**

> Sind bei jedem Auslassen dreimal die volle Anzahl höchstens viermal die zugelassene Restzahl, wird höchstens ein Viertel der ausgelassenen Fälle abgelehnt.

*Lean:* `Research.RevisionMemory.adjusted_quota` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Korrektur verwendet die Größe einschließlich des ausgelassenen Falls.

**KM-917 · NEC · Beobachteter kritischer Wert**

> Jeder kritische Wert ist der Wert mindestens eines beobachteten Falls.

*Lean:* `Research.RevisionMemory.critical_attained` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine freie Interpolation ist für die höchste zulässige Schwelle unnötig.

**KM-918 · IMP · Wechsel der Verteilung**

> Eine auf einem Fall vollständig erfüllte Quote kann auf einem anderen Fall bei derselben Schwelle vollständig verfehlt werden.

*Lean:* `Research.RevisionMemory.distribution_shift` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Abdeckung auf einem Bestand ist keine unbedingte Garantie für künftige Texte.

**KM-919 · LAW · Endliche Annahmegrenzen**

> Jede nichtleere Annahmemenge ist auch mit ihrem kleinsten beobachteten angenommenen Wert als Schwelle erreichbar.

*Lean:* `Research.RevisionMemory.finite_acceptance` · *Geltung:* Rationale Werte einer festen Auswahl. Mengen von Beobachtungen und empirische Quoten sind endlich. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zusammen mit vollständiger Ablehnung genügen endlich viele Vergleiche.

**KM-920 · SUF · Gleichzeitige Antworten getrennt halten**

> Der Ausschluss fremder alter und vorgeschlagener Stellen verhindert bei jeder Teilfreigabe neue Gleichheiten.

*Lean:* `Research.RevisionMemory.separate_suffices` · *Geltung:* Paarvergleich bisher verschiedener Stellen mit symmetrischer Vergleichsrelation und festen Vorschlägen. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Prüfung kann alle unabhängigen Vorschläge gleichzeitig betrachten.

**KM-921 · NEC · Einzelne Wechsel**

> Jeder freigegebene Vorschlag muss sich von der bisher verschiedenen alten Stelle seines Gegenübers unterscheiden.

*Lean:* `Research.RevisionMemory.vacant_necessary` · *Geltung:* Paarvergleich bisher verschiedener Stellen mit symmetrischer Vergleichsrelation und festen Vorschlägen. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schon die alleinige Freigabe könnte zwei Antworten zusammenlegen.

**KM-922 · NEC · Zwei Wechsel**

> Zwei freigegebene Vorschläge für ein geprüftes Paar mit verschiedenen alten Stellen müssen verschieden sein.

*Lean:* `Research.RevisionMemory.distinct_necessary` · *Geltung:* Paarvergleich bisher verschiedener Stellen mit symmetrischer Vergleichsrelation und festen Vorschlägen. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Vergleich nur mit alten Stellen reicht bei gemeinsamer Ausgabe nicht.

**KM-923 · LAW · Kriterium für unabhängige Freigabe**

> Eine Freigabemenge verhindert für jede Teilmenge neue Gleichheiten genau dann, wenn jeder zugelassene Vorschlag die fremde alte Stelle sowie alle zugelassenen fremden Vorschläge meidet.

*Lean:* `Research.RevisionMemory.independent_iff` · *Geltung:* Paarvergleich bisher verschiedener Stellen mit symmetrischer Vergleichsrelation und festen Vorschlägen. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Damit lässt sich die formale Bedingung paarweise prüfen.

**KM-924 · LAW · Größte Freigabe bei verschiedenen Zielen**

> Sind die Vorschläge für jedes geprüfte Paar mit verschiedenen Ausgangsstellen verschieden, so erfüllt jeder unabhängig zulässige Wechsel die gemeinsame Prüfung.

*Lean:* `Research.RevisionMemory.maximal_if_distinct` · *Geltung:* Paarvergleich bisher verschiedener Stellen mit symmetrischer Vergleichsrelation und festen Vorschlägen. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ohne konkurrierende Ziele sperrt die Prüfung keinen unabhängig zulässigen Vorschlag.

**KM-925 · IMP · Konkurrierende Vorschläge**

> Zwei Vorschläge für dieselbe freie Stelle können die gemeinsame Prüfung verfehlen, obwohl die Freigabe eines der beiden sicher wäre.

*Lean:* `Research.RevisionMemory.two_competitors` · *Geltung:* Paarvergleich bisher verschiedener Stellen mit symmetrischer Vergleichsrelation und festen Vorschlägen. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei Konflikten darf die Prüfung mehr Wechsel als nötig sperren.

**KM-926 · LAW · Kopplung über geteilte Eingänge**

> Die Spannungsänderung beim Abruf entspricht der Schnittgröße mal dem einzelnen Korrekturschritt.

*Lean:* `Research.SupportMemory.overlap_update` · *Geltung:* Ein lokaler Schritt mit rationalen Gewichten, Viertelrate und binären Eingängen vor zeitlicher Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gemeinsame aktive Eingänge sagen die sofortige Fremdwirkung vorher.

**KM-927 · LAW · Wiederholung derselben Eingabe**

> Die erneute Spannung eines nichtleeren Musters ist drei Viertel des früheren Werts plus ein Viertel des Ziels.

*Lean:* `Research.SupportMemory.same_cue` · *Geltung:* Ein lokaler Schritt mit rationalen Gewichten, Viertelrate und binären Eingängen vor zeitlicher Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine direkte Lehrprobe hat einen exakten Sollwert.

**KM-928 · LAW · Abnahme des quadratischen Fehlers**

> Bei identischer nichtleerer Eingabe bleiben unmittelbar neun Sechzehntel des ursprünglichen quadratischen Fehlers.

*Lean:* `Research.SupportMemory.error_contraction` · *Geltung:* Ein lokaler Schritt mit rationalen Gewichten, Viertelrate und binären Eingängen vor zeitlicher Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Damit ist der lokale Lernerfolg quantifizierbar.

**KM-929 · SUF · Unabhängige Kontakte**

> Ein disjunktes Abrufmuster behält seine Spannung während einer Korrektur vollständig.

*Lean:* `Research.SupportMemory.disjoint_unchanged` · *Geltung:* Ein lokaler Schritt mit rationalen Gewichten, Viertelrate und binären Eingängen vor zeitlicher Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Freie Kontakte können vorhandene Ausgaben schützen.

**KM-930 · LAW · Kriterium unveränderter Spannung**

> Die Spannung bleibt genau bei disjunkten Mustern oder bereits getroffenem Unterrichtsziel unverändert.

*Lean:* `Research.SupportMemory.preservation_iff` · *Geltung:* Ein lokaler Schritt mit rationalen Gewichten, Viertelrate und binären Eingängen vor zeitlicher Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei einer wirksamen Korrektur muss ein überlappender Abruf mit einer Änderung rechnen.

**KM-931 · LAW · Gemeinsame Wirkung der Ausgänge**

> Die Spannungsdifferenz folgt derselben Viertelregel mit der Differenz beider Lehrziele.

*Lean:* `Research.SupportMemory.separate_channels` · *Geltung:* Ein lokaler Schritt mit rationalen Gewichten, Viertelrate und binären Eingängen vor zeitlicher Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine verfehlte lösbare Frage hat ein anderes Ziel als eine unbelegte.

**KM-932 · LAW · Grenze der Fremdwirkung**

> Die absolute Spannungsänderung jedes Abrufs ist höchstens ein Viertel des Betrags des Lehrfehlers.

*Lean:* `Research.SupportMemory.drift_bound` · *Geltung:* Ein lokaler Schritt mit rationalen Gewichten, Viertelrate und binären Eingängen vor zeitlicher Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Einzelne Lernschritte haben eine messbare lokale Grenze.

**KM-933 · LAW · Mehrwert gegenüber Enthaltung**

> Die Gesamtwertung ergibt sich aus der Wertung ständiger Enthaltung plus der Summe der Differenzen von richtiger Ausgabe und fehlender Lösung.

*Lean:* `Research.SupportMemory.advantage` · *Geltung:* Endliche Ausgaben auf einer festen Fragenmenge und rationale Werte gegenüber Enthaltung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beide Anteile müssen getrennt gemessen werden.

**KM-934 · LAW · Gewinn gegenüber Schweigen**

> Eine Auswahl ist mindestens so gut wie Schweigen genau dann, wenn ihr Wert für richtige Ausgaben ihren Wert für fehlende Lösungen erreicht.

*Lean:* `Research.SupportMemory.silence_iff` · *Geltung:* Endliche Ausgaben auf einer festen Fragenmenge und rationale Werte gegenüber Enthaltung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die bloße Zahl der Ausgaben entscheidet den Vergleich nicht.

**KM-935 · IMP · Beantwortbarkeit allein genügt nicht**

> Trotz kleinerer Wahrscheinlichkeit einer fehlenden Lösung kann der erwartete Gewinn einer Frage kleiner sein.

*Lean:* `Research.SupportMemory.answerability_fails` · *Geltung:* Endliche Ausgaben auf einer festen Fragenmenge und rationale Werte gegenüber Enthaltung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der konkrete Antwortvorschlag beeinflusst die Freigabe.

**KM-936 · LAW · Einzelner Tausch**

> Beim Tausch einer gewählten mit einer freien Stelle ändert sich die Summe genau um die Differenz der beiden Werte.

*Lean:* `Research.SupportMemory.swap_difference` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine einzelne Umkehr kann Fehlordnung bezeugen.

**KM-937 · NEC · Reihenfolge der Gewinner**

> In jeder optimalen Auswahl muss jeder gewählte Wert jeden ausgelassenen erreichen oder übersteigen.

*Lean:* `Research.SupportMemory.necessary_order` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein strenger Verstoß gibt einen verbessernden Tausch an.

**KM-938 · LAW · Geteilte Entscheidungen**

> Die Differenz zweier Summen hängt nur von den unterschiedlichen Mitgliedern der beiden Mengen ab.

*Lean:* `Research.SupportMemory.cancel_common` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleiche Freigaben müssen im Vergleich nicht erneut erklärt werden.

**KM-939 · LAW · Schranke aus Einzelvergleichen**

> Bei gleichem Umfang und einem möglichen Vorteil bis e je Tausch ist der Gesamtvorteil höchstens e mal die Anzahl hinzugekommener Fälle.

*Lean:* `Research.SupportMemory.boundary_bound` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Vergleich kann auf tatsächlich ausgetauschte Fälle beschränkt werden.

**KM-940 · SUF · Ausreichende Reihenfolge**

> Hat jede gewählte Frage mindestens den Wert jeder ungewählten, erreicht die Auswahl die größte Summe ihrer Größe.

*Lean:* `Research.SupportMemory.sufficient_order` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Für ein festes Budget genügt die sortierte Auswahl.

**KM-941 · LAW · Optimale Freigabe bei fester Größe**

> Maximale Summe und Ordnung über der Grenze sind äquivalent.

*Lean:* `Research.SupportMemory.order_iff` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Nachrechnung kann eine Auswahl mit einem Grenzvergleich prüfen.

**KM-942 · LAW · Optimale Gesamtwertung**

> Bei fester Ausgabezahl ist die Gesamtwertung genau bei geordneter Auswahl nach der Nutzendifferenz maximal.

*Lean:* `Research.SupportMemory.correct_budget` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Reihenfolge der beiden Kanäle wird an der eigentlichen Aufgabe gemessen.

**KM-943 · LAW · Fehlerkosten einer Schätzung**

> Bei einheitlicher Abweichung bis e kann eine Alternative höchstens zweimal e je ersetzter Frage gewinnen.

*Lean:* `Research.SupportMemory.regret` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage setzt eine gesondert begründete Fehlergrenze voraus.

**KM-944 · LAW · Fehler beider Ausgänge**

> Die Abweichung der Wertdifferenz ist durch die Summe der beiden Einzelfehler begrenzt.

*Lean:* `Research.SupportMemory.two_errors` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Fehlergrenzen für getrennte Kanäle lassen sich zusammensetzen.

**KM-945 · SUF · Stabile Auswahl**

> Ein Abstand von mindestens zweimal e über der Grenze erhält die Optimalität bei jeder Abweichung bis e.

*Lean:* `Research.SupportMemory.stable_selection` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch bei Gleichstand kann eine Menge optimal bleiben.

**KM-946 · LAW · Gegenläufige Störung**

> Das Absenken aller gewählten und Anheben aller übrigen Werte um e hält die Fehlergrenze e ein.

*Lean:* `Research.SupportMemory.extremes_allowed` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der gemeinsame Extremfall liefert einen Zeugen für die notwendige Bedingung.

**KM-947 · LAW · Exaktes Stabilitätskriterium**

> Eine Auswahl bleibt bei jeder Störung bis e genau dann optimal, wenn jeder Grenzvergleich mindestens zweimal e Abstand hat.

*Lean:* `Research.SupportMemory.robust_iff` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Grenzabstand entscheidet über Robustheit bei festen Vorschlägen.

**KM-948 · SUF · Gemeinsame Freigabeschwelle**

> Alle Werte auf oder über einer Grenze bilden eine geordnete Auswahl.

*Lean:* `Research.SupportMemory.strict_cut` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei der erreichten Größe ist diese Auswahl optimal für die verwendeten Werte.

**KM-949 · IMP · Geteilte Gleichstände**

> Keine einheitliche inklusive Schwelle kann einen Gleichstand in einen gewählten und einen abgewiesenen Fall teilen.

*Lean:* `Research.SupportMemory.tie_obstruction` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei fester Zahl ist gegebenenfalls eine eigene Gleichstandsregel nötig.

**KM-950 · IMP · Schätzung und Erfolg**

> Eine optimale Wahl nach geschätzten Werten kann bei gleicher Zahl nach den wahren Werten schlechter sein.

*Lean:* `Research.SupportMemory.no_budget_protection` · *Geltung:* Endliche feste Vorschläge mit rationalen Werten, gleicher Ausgabezahl und gegebenenfalls punktweiser Störgrenze. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Ordnungszertifikat belegt keinen empirischen Vorteil.

**KM-951 · LAW · Wert des Speicherwechsels**

> Die Differenz zur bisherigen Auslese ist die Summe der Unterschiede auf den tatsächlich gewechselten Eingaben.

*Lean:* `Research.SupportMemory.routing_difference` · *Geltung:* Zwei feste Leser mit rationalen Werten je Eingabe und deterministischer Bereichswahl. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die alte Leistung lässt sich an den geänderten Fällen auditieren.

**KM-952 · LAW · Bestmöglicher Leser je Eingabe**

> Der Vergleich beider tatsächlicher Gewinne liefert das punktweise Maximum.

*Lean:* `Research.SupportMemory.optimal_route` · *Geltung:* Zwei feste Leser mit rationalen Werten je Eingabe und deterministischer Bereichswahl. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die hypothetische obere Grenze setzt Wissen über die Lösungen voraus.

**KM-953 · LAW · Kosten einer Fehlleitung**

> Eine falsche Wahl kostet genau den Betrag der Differenz der Leserwerte.

*Lean:* `Research.SupportMemory.regret_one` · *Geltung:* Zwei feste Leser mit rationalen Werten je Eingabe und deterministischer Bereichswahl. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nicht jeder Fehler bei der Herkunftserkennung ändert den Nutzen.

**KM-954 · LAW · Gesamtverlust der Bereichswahl**

> Der Abstand zum punktweisen Maximum ist die Summe der absoluten Wertunterschiede auf sämtlichen Fehlleitungen.

*Lean:* `Research.SupportMemory.route_regret` · *Geltung:* Zwei feste Leser mit rationalen Werten je Eingabe und deterministischer Bereichswahl. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schalterfehler werden nach ihrer Wirkung auf richtige Antworten gewichtet.

**KM-955 · LAW · Schadensfreie Bereichswahl**

> Alle bisherigen Werte bleiben mindestens erhalten genau dann, wenn bei jeder Verschlechterung der alte Leser aktiv bleibt.

*Lean:* `Research.SupportMemory.no_damage_iff` · *Geltung:* Zwei feste Leser mit rationalen Werten je Eingabe und deterministischer Bereichswahl. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein globaler Nettozuwachs ist eine schwächere Bedingung.

**KM-956 · IMP · Unvereinbare Speicherwahl**

> Identische Kodierungen mit entgegengesetzt strikter Präferenz erzwingen für jeden festen Schalter mindestens einen Verlust.

*Lean:* `Research.SupportMemory.ambiguous_route` · *Geltung:* Zwei feste Leser mit rationalen Werten je Eingabe und deterministischer Bereichswahl. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehr Kapazität hinter einem identischen Signal kann diesen Konflikt nicht beheben.

**KM-957 · LAW · Ausreichende Information für Speicherwahl**

> Eine deterministische Wahl mit punktweise bestem Ergebnis existiert genau dann, wenn keine Kodierung entgegengesetzte strikte Präferenzen vereinigt.

*Lean:* `Research.SupportMemory.best_information` · *Geltung:* Zwei feste Leser mit rationalen Werten je Eingabe und deterministischer Bereichswahl. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Prüfung muss auch Gleichstände erlauben.

**KM-958 · LAW · Verschiebung eines Pfadwerts**

> Der Wert eines Pfads ändert sich um Schrittweite mal Skalarprodukt von Update und Eingangsvektor.

*Lean:* `Research.QuantityMemory.shift` · *Geltung:* Endlicher Träger, rationale Gewichte und Vielfachheiten vor Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Fremdeffekte hängen von den beteiligten Kontakten ab.

**KM-959 · LAW · Abstand als Einzelwert**

> Die Differenz zweier Pfadwerte ist der Wert der Differenz ihrer Aktivitätsvektoren.

*Lean:* `Research.QuantityMemory.contrast` · *Geltung:* Endlicher Träger, rationale Gewichte und Vielfachheiten vor Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Korrektur darf die Häufigkeit mehrfacher Eingänge berücksichtigen.

**KM-960 · LAW · Gemeinsame Komponenten**

> Gleiche Vielfachheiten in beiden Pfaden löschen den Korrekturanteil eines Kontakts aus.

*Lean:* `Research.QuantityMemory.cancellation` · *Geltung:* Endlicher Träger, rationale Gewichte und Vielfachheiten vor Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wiederverwendete Teile einer Rechnung müssen nicht umgelernt werden.

**KM-961 · LAW · Positive Norm**

> Ein abweichender Kontakt im Träger genügt für eine positive quadratische Norm.

*Lean:* `Research.QuantityMemory.positive_norm` · *Geltung:* Endlicher Träger, rationale Gewichte und Vielfachheiten vor Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Korrektur in Differenzrichtung ist dann definiert.

**KM-962 · LAW · Abstand nach Korrektur**

> Eine ungekappte, durch die quadratische Norm geteilte Korrektur setzt den Kontrast genau auf eins.

*Lean:* `Research.QuantityMemory.margin_step` · *Geltung:* Endlicher Träger, rationale Gewichte und Vielfachheiten vor Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gilt vor Rundung und Zeitmittelung.

**KM-963 · LAW · Begrenzte Korrektur**

> Liegt die quadratische Norm unter der fehlenden Marge, erreicht ein Schritt der Länge eins entlang der Differenz das Ziel nicht.

*Lean:* `Research.QuantityMemory.clipping` · *Geltung:* Endlicher Träger, rationale Gewichte und Vielfachheiten vor Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Begrenzung kann weitere Lektionen nötig machen.

**KM-964 · LAW · Exakter Erhalt**

> Bei von null verschiedener Schrittweite bleibt der Wert eines anderen Pfads genau bei Orthogonalität erhalten.

*Lean:* `Research.QuantityMemory.preserve` · *Geltung:* Endlicher Träger, rationale Gewichte und Vielfachheiten vor Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Kontaktüberlapp allein erzwingt keinen Schaden.

**KM-965 · LAW · Weitere Konkurrenz**

> Die strikte Ordnung zweier Pfade nach einer Änderung ist durch Ausgangsabstand und Projektion der Änderung bestimmt.

*Lean:* `Research.QuantityMemory.competitor` · *Geltung:* Endlicher Träger, rationale Gewichte und Vielfachheiten vor Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch weitere Rivalen sind zu prüfen.

**KM-966 · LAW · Untrennbare Pfade**

> Gleiche Aktivitätsvektoren auf dem Träger ergeben bei allen Gewichten denselben Wert.

*Lean:* `Research.QuantityMemory.tied_paths` · *Geltung:* Endlicher Träger, rationale Gewichte und Vielfachheiten vor Mittelung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nachgeschaltetes Lernen trennt solche Eingänge nicht.

**KM-967 · LAW · Feste Wahl je Text**

> Die Erfolge eines gemeinsamen Schalters überschreiten die größere der beiden Trefferzahlen nicht.

*Lean:* `Research.QuantityMemory.shared_bound` · *Geltung:* Feste Kandidaten beider Zweige je Frage und Anzahlen exakter Treffer. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Auslese innerhalb jedes Bereichs darf die Frage weiterhin sehen.

**KM-968 · LAW · Erreichbare Textgrenze**

> Die Wahl der auf dem Text erfolgreicheren Auslese erreicht die Grenze für einen festen Schalter.

*Lean:* `Research.QuantityMemory.shared_attained` · *Geltung:* Feste Kandidaten beider Zweige je Frage und Anzahlen exakter Treffer. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Diese Obergrenze verwendet die später bekannten Urteile.

**KM-969 · LAW · Wert einer feineren Wahl**

> Der Unterschied beider idealer Wahlen ist die kleinere Zahl der jeweils exklusiven Treffer.

*Lean:* `Research.QuantityMemory.switch_value` · *Geltung:* Feste Kandidaten beider Zweige je Frage und Anzahlen exakter Treffer. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gemeinsame Treffer liefern keinen Vorteil für das Umschalten.

**KM-970 · LAW · Strikter Vorteil**

> Die ideale Einzelwahl schlägt die ideale Textwahl genau dann, wenn beide Auslesen mindestens einen exklusiven Treffer haben.

*Lean:* `Research.QuantityMemory.strict_switch` · *Geltung:* Feste Kandidaten beider Zweige je Frage und Anzahlen exakter Treffer. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Damit lassen sich informative Absätze identifizieren.

**KM-971 · LAW · Summierter Gewinn**

> Bei mehreren Texten addieren sich die Verluste der jeweiligen festen Wahl zur gesamten Differenz der Grenzen.

*Lean:* `Research.QuantityMemory.group_gain` · *Geltung:* Feste Kandidaten beider Zweige je Frage und Anzahlen exakter Treffer. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zuordnung der Fragen zu Absätzen ist relevant.

**KM-972 · LAW · Kosten von Fehlentscheidungen**

> Die tatsächliche Wahl schlägt die ideale Textwahl genau dann, wenn ihre Verluste unter der Zahl erzwungener Konflikte bleiben.

*Lean:* `Research.QuantityMemory.paying_for_errors` · *Geltung:* Feste Kandidaten beider Zweige je Frage und Anzahlen exakter Treffer. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine größere Auswahl allein genügt nicht.

**KM-973 · LAW · Zusammenlegen von Texten**

> Beim Erzwingen eines gemeinsamen Schalters für zwei Gruppen kann die Mindestzahl verpasster Treffer nur wachsen.

*Lean:* `Research.QuantityMemory.merge_cost` · *Geltung:* Feste Kandidaten beider Zweige je Frage und Anzahlen exakter Treffer. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine feinere Kodierung kann die Grenze anheben.

**KM-974 · LAW · Entgegengesetzte Mehrheiten**

> Strikt mehr Verlust beim Zusammenlegen entsteht genau bei gegenläufigen strikten Mehrheiten der exklusiven Treffer.

*Lean:* `Research.QuantityMemory.opposing_groups` · *Geltung:* Feste Kandidaten beider Zweige je Frage und Anzahlen exakter Treffer. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Heterogenität innerhalb eines Textes ist messbar.

**KM-975 · LAW · Wirkung der Zahlenänderung**

> Bei einer Änderung um aufeinanderfolgende Dreierpotenzen ist der Zuwachs des Skalarprodukts die erste Schrittweite mal Koeffizientencode.

*Lean:* `Research.QuantityMemory.edit_effect` · *Geltung:* Ganzzahlige affine Ausdrücke, für die Identifikation feste Länge und Koeffizienten aus −1, 0, 1. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine gezielte zweite Beobachtung kann mehrere einzelne Eingriffe ersetzen.

**KM-976 · LAW · Differenz ohne konstanten Term**

> Die Differenz zweier Antworten desselben affinen Ausdrucks hängt allein von Schrittweite und Koeffizienten ab.

*Lean:* `Research.QuantityMemory.observed_change` · *Geltung:* Ganzzahlige affine Ausdrücke, für die Identifikation feste Länge und Koeffizienten aus −1, 0, 1. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein konstanter Fehler kann diesen Vergleich bestehen.

**KM-977 · LAW · Eindeutige erste Stelle**

> Bei einer vorzeichenbehafteten Dreierdarstellung bestimmen gleiche Werte dieselbe erste Stelle und denselben Rest.

*Lean:* `Research.QuantityMemory.digit_unique` · *Geltung:* Ganzzahlige affine Ausdrücke, für die Identifikation feste Länge und Koeffizienten aus −1, 0, 1. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Nachweis zerlegt eine Änderung in einzelne Beiträge.

**KM-978 · LAW · Eindeutiger Koeffizientencode**

> Der Code ist für gleich lange Vektoren mit Einträgen aus minus eins, null und eins injektiv.

*Lean:* `Research.QuantityMemory.code_injective` · *Geltung:* Ganzzahlige affine Ausdrücke, für die Identifikation feste Länge und Koeffizienten aus −1, 0, 1. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Reihenfolge der Zahlennennungen muss feststehen.

**KM-979 · LAW · Erkennung gleicher Operanden**

> Bei einem Eingriff mit Schrittweite ungleich null stimmen die Änderungen genau bei gleichen Koeffizienten überein.

*Lean:* `Research.QuantityMemory.operands_iff` · *Geltung:* Ganzzahlige affine Ausdrücke, für die Identifikation feste Länge und Koeffizienten aus −1, 0, 1. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beide Programme dürfen unterschiedliche konstante Terme haben.

**KM-980 · LAW · Vollständige Identifikation**

> Zwei übereinstimmende Antworten vor und nach dem Eingriff bestimmen auch den konstanten Term eindeutig.

*Lean:* `Research.QuantityMemory.identify` · *Geltung:* Ganzzahlige affine Ausdrücke, für die Identifikation feste Länge und Koeffizienten aus −1, 0, 1. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Rechenwege müssen über beide Eingaben fest bleiben.

**KM-981 · LAW · Übertragung des Ausdrucks**

> Nach Identifikation stimmen die zwei festen Ausdrücke auf allen weiteren Wertelisten überein.

*Lean:* `Research.QuantityMemory.transfer` · *Geltung:* Ganzzahlige affine Ausdrücke, für die Identifikation feste Länge und Koeffizienten aus −1, 0, 1. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Dies ist keine Garantie für einen Wechsel der ausgewählten Pfade.

**KM-982 · LAW · Fehlende Reaktion**

> Ein verschwindender Code beschränkter Koeffizienten verlangt ausschließlich Nulleinträge.

*Lean:* `Research.QuantityMemory.zero_response` · *Geltung:* Ganzzahlige affine Ausdrücke, für die Identifikation feste Länge und Koeffizienten aus −1, 0, 1. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei festem Ausdruck verrät dies fehlenden Zahleneinfluss.

**KM-983 · LAW · Zwei Eingabestellen**

> Der Code zweier Koeffizienten ist die erste Stelle plus dreimal die zweite.

*Lean:* `Research.QuantityMemory.two_mentions` · *Geltung:* Zwei ganzzahlige Eingaben mit Schrittweiten k und 3k. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kleine Beispiele werden direkt nachgerechnet.

**KM-984 · LAW · Betrag einer Differenz**

> Bei gleicher Orientierung der Größenrelation sinkt der Abstand der ersten beiden Werte um zweimal die Schrittweite.

*Lean:* `Research.QuantityMemory.difference_probe` · *Geltung:* Zwei ganzzahlige Eingaben mit Schrittweiten k und 3k. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Für absolute Differenzen ist ein Vorzeichenwechsel zu kontrollieren.

**KM-985 · LAW · Zuwachs einer Summe**

> Die Summe der ersten beiden Werte steigt um viermal die Schrittweite.

*Lean:* `Research.QuantityMemory.sum_probe` · *Geltung:* Zwei ganzzahlige Eingaben mit Schrittweiten k und 3k. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Reaktion unterscheidet sich von einer Kopie.

**KM-986 · IMP · Zweierpotenzen reichen nicht**

> Eine Kopie der ersten Zahl und eine gerichtete Differenz reagieren auf die Änderungen eins und zwei gleich.

*Lean:* `Research.QuantityMemory.binary_collision` · *Geltung:* Explizites Gegenbeispiel mit ganzzahligen Werten. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Vorzeichen ermöglicht Überträge zwischen den Stellen.

**KM-987 · IMP · Mehrfache Verwendung**

> Mit einem Koeffizienten zwei können auch die Dreiercodes verschiedener Pfade zusammenfallen.

*Lean:* `Research.QuantityMemory.unbounded_collision` · *Geltung:* Explizites Gegenbeispiel mit ganzzahligen Werten. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Koeffizientengrenze darf nicht entfallen.

**KM-988 · IMP · Einzelbeispiel**

> Eine konstante Ausgabe kann eine Summe auf einem Beispiel treffen und beim Eingriff verfehlen.

*Lean:* `Research.QuantityMemory.single_observation` · *Geltung:* Explizites Gegenbeispiel mit ganzzahligen Werten. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Antwortgleichheit lässt die verwendeten Zahlen offen.

**KM-989 · IMP · Wechselnde Rechenwege**

> Zwei verschiedene konstante Ausgaben treffen eine Summe bei beiden Prüfungen und können danach scheitern.

*Lean:* `Research.QuantityMemory.changing_path` · *Geltung:* Explizites Gegenbeispiel mit ganzzahligen Werten. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G18 Selbstständige Fehlerkorrektur, G19 Erkennen eigener Wissenslücken · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Stabilität des Rechenwegs muss gesondert geprüft werden.

**KM-990 · IMP · Verlust der Reihenfolge**

> Ein permutationsinvarianter Code kann zwei Folgen mit vertauschten verschiedenen Randzeichen bei gleicher Randfrage nicht beide korrekt beantworten.

*Lean:* `Research.Cognitive.RelativeBinding.no_shared_answer` · *Geltung:* Beliebiger Coderaum, fester deterministischer Leser ohne weitere Eingänge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehr nachgeschaltete Zellen können die verlorene Unterscheidung nicht zurückholen.

**KM-991 · SUF · Gerichtete Nachbarschaft**

> Ein einziges offenes Tor zur Randmarke auf der gesuchten Seite gibt für jede Folge das richtige Zeichen weiter, selbst bei umgeordneten Paaren.

*Lean:* `Research.Cognitive.RelativeBinding.unordered_pairs_suffice` · *Geltung:* Ein Segment mit zwei gleichen Randmarken, unmittelbare gerichtete Nachbarn, vollständige Vorschlagsliste. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G11 Abstraktion und Konzeptbildung, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Reihenfolge der Paare ist entbehrlich, wenn die Nachbarseite im Paar erhalten bleibt.

**KM-992 · NEC · Kurze Prüfungen legen die Tore fest**

> Einzelzeichen und Verdopplungen für jedes Zeichen sowie ein einziges ungleiches Paar erzwingen bei exakter Auslese die geforderte Belegung.

*Lean:* `Research.Cognitive.RelativeBinding.gate_of_short_tests` · *Geltung:* Zwei unmittelbare Nachbarn, nachbarabhängige Tore, keine Zusammenfassung mehrfacher Vorschläge. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* KM-991 · *Status:* bewiesen

*NERVA:* Der Test hängt vom Ausgabeverfahren ab. Eine Mehrheitswahl verändert die Aufgabe.

**KM-993 · LAW · Zwei Segmente liefern zwei Vorschlagslisten**

> Eine innere Randmarke verkettet die Vorschläge der getrennt gelesenen Segmente.

*Lean:* `Research.Cognitive.RelativeBinding.two_segments` · *Geltung:* Gleiche Markierung innen und außen, identische ortsunabhängige Tore. · *Annahmen:* — · *Ziele:* G11 Abstraktion und Konzeptbildung, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Wahl des gefragten Ordners bleibt eine zusätzliche Bindungsaufgabe.

**KM-994 · LAW · Zwei gleichgerichtete Beobachtungen**

> Zwei gleiche beobachtete Koinzidenzbits legen die Aktivität des Kontakts aus jedem der fünf Zustände fest.

*Lean:* `Research.Cognitive.ContextContact.active_after_two` · *Geltung:* Nur anwesende Eingänge zählen als Beobachtungen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wiederholte Gegenbelege lösen auch einen geschützten Kontakt.

**KM-995 · SUF · Erhalt bei vereinzelten Konflikten**

> Ein geschützter Kontakt bleibt über beliebig viele Konflikte aktiv, wenn zwischen je zwei Konflikten eine Bestätigung liegt.

*Lean:* `Research.Cognitive.ContextContact.protected_retention` · *Geltung:* Lokale Folge ab dem geschützten Zustand. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage betrifft die Aktivität eines einzelnen Kontakts. Falsche Konkurrenten können trotzdem öffnen.

**KM-996 · SUF · Gemeinsame Revision eines Kontaktspeichers**

> Unberührte richtige Tore und pro übrigem Tor zwei abschließende Beobachtungen in der gewünschten Richtung genügen für die gemeinsame Zielbelegung.

*Lean:* `Research.Cognitive.ContextContact.retain_and_revise` · *Geltung:* Dieselbe Eingangsfolge für alle Tore. Die letzten zwei Belege können zeitlich versetzt sein. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G9 Lernstabilität bei korrigierbarem Wissen, G13 Selektive Aufmerksamkeit · *Hängt ab von:* KM-994 · *Status:* bewiesen

*NERVA:* Die Wirkung lokaler Evidenz lässt sich von ihrer Verfügbarkeit trennen.

**KM-997 · SUF · Erwerb zweier Randrollen**

> Sechs Vorführungen auf drei zyklischen Paaren verschiedener Zeichen genügen für beide Randabfragen auf beliebigen Zeichenfolgen aus demselben Speicher.

*Lean:* `Research.Integration.LearnedBinding.joint_transfer` · *Geltung:* Leerer Start, ein Segment, direkte Nachbarn, geteilte Kontakte, zwei Abfragesignale und vorgeführte Zeichenidentität. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination, G11 Abstraktion und Konzeptbildung, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zuordnung der Abfragen wird gelernt. Das Reizformat mit Randmarken ist vorgegeben.

**KM-998 · SUF · Untergrenze der gemeinsamen Stütze**

> Nach 24 Paaren aus jeweils einer Bestätigung und einem Widerspruch bleiben selbst nach sechs weiteren Beobachtungen mindestens 18 Punkte.

*Lean:* `Research.Cognitive.ContextSupport.after_twenty_four` · *Geltung:* Start null, Zunahme um zwei und Abnahme um eins, Sättigung bei 0 und 31. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G9 Lernstabilität bei korrigierbarem Wissen, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Schwelle bis 18 erhält hier die Auslese. Gleiche Gesamthäufigkeiten ohne die Paarbedingung genügen nicht.

**KM-999 · IMP · Gleiches Fenster bei zwei Randabständen**

> Für zwei Streifen verlangt dasselbe Fenster einmal die Ausgabe am ersten Ort und einmal Stille am dritten Ort.

*Lean:* `Research.Cognitive.SpacingCollision.no_joint_local` · *Geltung:* Radius drei, gemeinsamer deterministischer Leser ohne Belegungsbit oder globale Nachwahl. Das Hintergrundalphabet darf sich mit den Zeichen überschneiden. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung, G11 Abstraktion und Konzeptbildung, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die zusätzliche Information über die belegten Nachbarstellen ist eine eigene Versuchsbedingung.

**KM-1000 · LAW · Gleiches Kontaktbudget**

> Der Ersatz eines vorhandenen Eingangs durch einen neuen lässt die Anzahl der Eingänge gleich.

*Lean:* `Research.Regionalization.budget` · *Geltung:* Endliche Mengen von Eingangskontakten, Austausch einer vorhandenen gegen eine neue Quelle. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Entwicklung kann Kontakte umverteilen, ohne zusätzliche Plätze zu belegen.

**KM-1001 · LAW · Geschützter Eingang**

> Jeder vorhandene Eingang außer dem ersetzten bleibt erhalten.

*Lean:* `Research.Regionalization.keep_wire` · *Geltung:* Endliche Mengen von Eingangskontakten, Austausch einer vorhandenen gegen eine neue Quelle. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein fest reservierter Kreis ist auch nach einem Tausch verfügbar.

**KM-1002 · LAW · Keine Selbstkontakte**

> Eine schleifenfreie Zeile bleibt beim Einsetzen einer anderen Quelle als der Zielzelle schleifenfrei.

*Lean:* `Research.Regionalization.no_self` · *Geltung:* Endliche Mengen von Eingangskontakten, Austausch einer vorhandenen gegen eine neue Quelle. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein lokales Verbot reicht für diese Invariante.

**KM-1003 · SUF · Grenze vollständiger Vernetzung**

> Sind Eingangszahl plus eins kleiner als Zellzahl, fehlt mindestens eine andere Quelle.

*Lean:* `Research.Regionalization.sparse` · *Geltung:* Endliche Mengen von Eingangskontakten, Austausch einer vorhandenen gegen eine neue Quelle. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Budget schließt Vollvernetzung aus, kann aber keine funktionale Trennung garantieren.

**KM-1004 · LAW · Weg längs der Vorgänger**

> Von jedem iterierten Vorgänger führt ein gerichteter Weg zur Zielzelle.

*Lean:* `Research.Regionalization.path` · *Geltung:* Gerichtete Eingangskanten mit geschütztem Vorgänger, beim Index n positiv. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Definition der Richtung für die Impulsübertragung.

**KM-1005 · SUF · Starke Erreichbarkeit**

> Durchläuft die geschützte Vorgängerfolge jedes Zieles alle Zellen, sind alle geordneten Paare erreichbar.

*Lean:* `Research.Regionalization.connected` · *Geltung:* Gerichtete Eingangskanten mit geschütztem Vorgänger, beim Index n positiv. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die aktive Übertragung hängt zusätzlich von Schwellen und Reizen ab.

**KM-1006 · NEC · Eingang über jede Grenze**

> Jede nichtleere echte Teilmenge eines solchen Netzes hat einen Eingang von außen.

*Lean:* `Research.Regionalization.across` · *Geltung:* Gerichtete Eingangskanten mit geschütztem Vorgänger, beim Index n positiv. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gruppen können strukturell verbunden bleiben.

**KM-1007 · LAW · Kreis erreicht alle Zellen**

> Auf Fin n führt wiederholtes Abziehen von eins von jeder Zelle zu jeder anderen.

*Lean:* `Research.Regionalization.ring` · *Geltung:* Gerichtete Eingangskanten mit geschütztem Vorgänger, beim Index n positiv. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Geschützter Vorgänger in EFR-01.

**KM-1008 · LAW · Index des Vorgängers**

> Der Vorgänger modulo n hat Index (i+n−1) mod n.

*Lean:* `Research.Regionalization.ring_index` · *Geltung:* Gerichtete Eingangskanten mit geschütztem Vorgänger, beim Index n positiv. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Brücke zwischen der mathematischen Richtung und dem ersten Eingang in Rust.

**KM-1009 · LAW · Ein lokaler Fortschritt**

> Wird eine gruppenfremde Quelle durch eine eigene ersetzt, sinkt die fremde Anzahl um eins.

*Lean:* `Research.Regionalization.progress` · *Geltung:* Feste beobachtete Partition bei einer Ersetzung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zuordnung erfolgt aus Sicht der Beobachtung.

**KM-1010 · SUF · Monotonie der fremden Eingänge**

> Wenn lokale Eingänge nur durch lokale Quellen ersetzt werden, wächst die fremde Anzahl nicht.

*Lean:* `Research.Regionalization.retain` · *Geltung:* Feste beobachtete Partition bei einer Ersetzung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Bedingung lässt Tausch unter gleichartigen Eingängen zu.

**KM-1011 · LAW · Eintrittshürde**

> Eine neue Quelle muss positiv und besser als der alte Wert plus achtmal Bestätigung sein.

*Lean:* `Research.Regionalization.barrier` · *Geltung:* Ganzzahlige Kandidatenwerte am ausgewählten Kontakt vor einem Tausch. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beide Grenzen wirken gleichzeitig.

**KM-1012 · SUF · Schutz durch wiederholte Bestätigung**

> Ein Vorteil von höchstens achtmal Bestätigung reicht zum Tausch nicht aus.

*Lean:* `Research.Regionalization.preserve` · *Geltung:* Ganzzahlige Kandidatenwerte am ausgewählten Kontakt vor einem Tausch. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Erfahrung kann einen Wechsel verhindern.

**KM-1013 · SUF · Überwindbarer Bestandsschutz**

> Ein positiver Vorteilskandidat mit Wert über Altwert plus 48 schlägt eine höchstens sechsfache Bestätigung.

*Lean:* `Research.Regionalization.replace` · *Geltung:* Ganzzahlige Kandidatenwerte am ausgewählten Kontakt vor einem Tausch. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Regel kann etablierte Verbindungen wieder auflösen.

**KM-1014 · SUF · Bedingte Gruppenstabilität**

> Wenn jeder fremde Bewerber an der lokalen Schutzhürde scheitert, erhöht kein akzeptierter Tausch die Zahl fremder Quellen.

*Lean:* `Research.Regionalization.stable` · *Geltung:* Ganzzahlige Kandidatenwerte am ausgewählten Kontakt vor einem Tausch. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Trennung der Werte ist empirisch zu untersuchen.

**KM-1015 · SUF · Annäherung an die Untergrenze**

> Bei strengem Abbau oberhalb der Grenze und Erhaltung darunter ist der Überschuss nach t Schritten höchstens Anfangsüberschuss minus t, bei null abgeschnitten.

*Lean:* `Research.Regionalization.saturation` · *Geltung:* Natürliche Anzahlen, strenger Fortschritt in jedem Schritt oberhalb der Grenze ohne späteren Rückfall. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schritte müssen genügend geeignete Kandidaten liefern.

**KM-1016 · SUF · Endliche Stabilisierung der Anzahl**

> Bei zusätzlicher unterer Schranke erreicht die Folge spätestens nach dem Anfangsüberschuss die Schranke und bleibt dort.

*Lean:* `Research.Regionalization.reaches_floor` · *Geltung:* Natürliche Anzahlen, strenger Fortschritt in jedem Schritt oberhalb der Grenze ohne späteren Rückfall. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Identität einzelner Kontakte darf weiter wechseln.

**KM-1017 · LAW · Selektiver Ausfall**

> Der Kontrast ist positiv genau bei größerem Schaden für die Zielfamilie als im Durchschnitt der drei übrigen.

*Lean:* `Research.Regionalization.selective` · *Geltung:* Ganzzahlige Trefferzahlen bei vier gleich häufigen Familien, beliebige gemeinsame Skalierung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gegenprobe für unspezifischen Signalverlust.

**KM-1018 · LAW · Gleichförmiger Ausfall**

> Gleicher mittlerer Verlust je Familie liefert Kontrast null.

*Lean:* `Research.Regionalization.uniform_cost` · *Geltung:* Ganzzahlige Trefferzahlen bei vier gleich häufigen Familien, beliebige gemeinsame Skalierung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auch ein großer Gesamtausfall kann unspezifisch sein.

**KM-1019 · IMP · Graph allein erzwingt keinen Funktionsverlust**

> Eine konstante Auslese hat auf jedem Graphen nach jeder Kantenänderung Kontrast null.

*Lean:* `Research.Regionalization.wiring_alone` · *Geltung:* Ganzzahlige Trefferzahlen bei vier gleich häufigen Familien, beliebige gemeinsame Skalierung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Modularität allein bestimmt keinen Verhaltensbeitrag.

**KM-1020 · LAW · Zwei Richtungen der Störung**

> Bei jeweils 16 Fällen pro Familie können Ausfälle beider Vorzeichen entstehen.

*Lean:* `Research.Regionalization.opposite_sign` · *Geltung:* Ganzzahlige Trefferzahlen bei vier gleich häufigen Familien, beliebige gemeinsame Skalierung. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Negative Werte bleiben in der Auswertung.

**KM-1021 · IMP · Doppelte Dissoziation schließt additive Erklärung aus**

> Bei streng größerem eigenem Ausfall in beiden Zeilen ist die Verlustmatrix keine Summe aus Gruppen- und Familienanteil.

*Lean:* `Research.Regionalization.nonadditive` · *Geltung:* Zwei Gruppen und zwei Familien, ganzzahlige kontrollbereinigte Schäden bei gleichem Nenner. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Familienunabhängiger Gruppenschaden allein erklärt diese Matrix nicht.

**KM-1022 · NEC · Summenbedingung der doppelten Dissoziation**

> Zwei gerichtete strenge Unterschiede implizieren eine höhere Diagonalsumme.

*Lean:* `Research.Regionalization.crossed_total` · *Geltung:* Zwei Gruppen und zwei Familien, ganzzahlige kontrollbereinigte Schäden bei gleichem Nenner. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Prüfung beider Richtungen ist strenger als ein Vergleich der Summen.

**KM-1023 · IMP · Summenbedingung reicht nicht**

> Eine einzelne diagonal betroffene Familie kann schon eine höhere Diagonalsumme erzeugen.

*Lean:* `Research.Regionalization.total_insufficient` · *Geltung:* Zwei Gruppen und zwei Familien, ganzzahlige kontrollbereinigte Schäden bei gleichem Nenner. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Deshalb werden die beiden gerichteten Unterschiede getrennt ausgewertet.

**KM-1029 · LAW · Additive Zerlegung eines Abstandes**

> Die Abstände zweier Ausgänge sind genau dann die Summe aus Vorgeschichte und Hinweis, wenn ihr Kreuzkontrast null ist.

*Lean:* `Research.RegionalRecall.split_iff` · *Geltung:* Ganzzahlige Ausgaben für zwei Reihenfolgen und zwei Hinweise. Nur eindeutige Gewinner zählen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein vierter Messwert prüft die additive Erklärung.

**KM-1030 · LAW · Vollständiges Antwortquartett**

> Vier Erfolge beim Zweiervergleich entsprechen genau dem strikten Vorzeichenwechsel in beiden Zeilen.

*Lean:* `Research.RegionalRecall.perfect_iff` · *Geltung:* Ganzzahlige Ausgaben für zwei Reihenfolgen und zwei Hinweise. Nur eindeutige Gewinner zählen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Höchstgleichstand führt zu keinem Treffer.

**KM-1031 · NEC · Mindestkontrast einer vollständigen Lösung**

> Bei vier strikten Erfolgen erreicht der ganzzahlige Kreuzkontrast mindestens vier.

*Lean:* `Research.RegionalRecall.contrast_bound` · *Geltung:* Ganzzahlige Ausgaben für zwei Reihenfolgen und zwei Hinweise. Nur eindeutige Gewinner zählen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Wechselwirkung ist erforderlich.

**KM-1032 · IMP · Grenze einer getrennten Auslese**

> Getrennt addierte Beiträge erreichen höchstens drei der vier Zweiervergleiche.

*Lean:* `Research.RegionalRecall.additive_bound` · *Geltung:* Ganzzahlige Ausgaben für zwei Reihenfolgen und zwei Hinweise. Nur eindeutige Gewinner zählen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Reihenfolge zu vertauschen prüft die Verbindung beider Informationen.

**KM-1033 · SUF · Erreichbarkeit von drei Treffern**

> Eine additive Tabelle mit genau drei Treffern existiert.

*Lean:* `Research.RegionalRecall.additive_sharp` · *Geltung:* Ganzzahlige Ausgaben für zwei Reihenfolgen und zwei Hinweise. Nur eindeutige Gewinner zählen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Grenze lässt sich beim Paarvergleich nicht weiter senken.

**KM-1034 · IMP · Hinweis ohne Erinnerung**

> Ohne Zugriff auf die Vorgeschichte sind höchstens zwei von vier Treffern möglich.

*Lean:* `Research.RegionalRecall.cue_only` · *Geltung:* Ganzzahlige Ausgaben für zwei Reihenfolgen und zwei Hinweise. Nur eindeutige Gewinner zählen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der letzte Reiz allein genügt nicht.

**KM-1035 · IMP · Erinnerung ohne Hinweis**

> Ohne Zugriff auf den Hinweis sind höchstens zwei von vier Treffern möglich.

*Lean:* `Research.RegionalRecall.history_only` · *Geltung:* Ganzzahlige Ausgaben für zwei Reihenfolgen und zwei Hinweise. Nur eindeutige Gewinner zählen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine erhaltene Spur ersetzt die Abfrage nicht.

**KM-1036 · IMP · Großer Kreuzkontrast reicht nicht**

> Eine Tabelle kann einen Kontrast von mindestens vier haben und trotzdem Fehler enthalten.

*Lean:* `Research.RegionalRecall.cross_insufficient` · *Geltung:* Ganzzahlige Ausgaben für zwei Reihenfolgen und zwei Hinweise. Nur eindeutige Gewinner zählen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die vier Entscheidungen sind einzeln zu prüfen.

**KM-1037 · NEC · Reduktion auf ein Ausgabepaar**

> Vier strikte Siege unter allen Ausgängen erzwingen die vier Vorzeichen für die beiden gefragten Werte.

*Lean:* `Research.RegionalRecall.strict_difference` · *Geltung:* Ganzzahlige Ausgaben für zwei Reihenfolgen und zwei Hinweise. Nur eindeutige Gewinner zählen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Obergrenze gilt auch bei weiteren Ausgängen.

**KM-1038 · LAW · Zerlegung auf einzelne Kontakte**

> Der Kontrast der linearen Auslese ist die gewichtete Summe der Produkte beider lokalen Differenzen.

*Lean:* `Research.RegionalRecall.mixed_cross` · *Geltung:* Endliche Summen lokaler Koinzidenzen mit linearer Auslese bzw. deren Eingangsbedingungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontaktbeiträge lassen sich der Wechselwirkung zuordnen.

**KM-1039 · NEC · Wirksame gemischte Antwort**

> Ein vollständiges Quartett erfordert mindestens eine gewichtete Zelle mit unterschiedlichen Antworten auf beide Vorgeschichten und beide Hinweise.

*Lean:* `Research.RegionalRecall.informative` · *Geltung:* Endliche Summen lokaler Koinzidenzen mit linearer Auslese bzw. deren Eingangsbedingungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Zelle muss beide Unterschiede zusammenbringen.

**KM-1040 · NEC · Veränderliche Quelle**

> Wechselt das Vorhandensein eines eingehenden Impulses, unterscheidet sich mindestens eine Quelle.

*Lean:* `Research.RegionalRecall.source_needed` · *Geltung:* Endliche Summen lokaler Koinzidenzen mit linearer Auslese bzw. deren Eingangsbedingungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Änderung braucht einen realen Eingang.

**KM-1041 · NEC · Bedingt erforderlicher Gruppenübergang**

> Wenn bei allen gewichteten hinweisempfindlichen Zellen die internen Eingänge unverändert bleiben, erzwingt vollständiger Erfolg eine veränderliche Quelle in einer anderen Gruppe.

*Lean:* `Research.RegionalRecall.crossing_needed` · *Geltung:* Endliche Summen lokaler Koinzidenzen mit linearer Auslese bzw. deren Eingangsbedingungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vor Anwendung ist die Annahme für die Eingangsdaten zu prüfen.

**KM-1042 · LAW · Lokale Koinzidenz**

> Bei Begrenzung beider Beiträge auf Schwelle minus eins ist ein Impuls genau bei vorhandenem Hinweis und mindestens einem eingehenden Impuls möglich.

*Lean:* `Research.RegionalRecall.coincidence` · *Geltung:* Endliche Summen lokaler Koinzidenzen mit linearer Auslese bzw. deren Eingangsbedingungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Binäre Regel für den letzten Schritt.

**KM-1043 · SUF · Vier gemischte Detektoren**

> Eine feste Konstruktion mit vier lokalen Produkten erfüllt alle vier Vorzeichen.

*Lean:* `Research.RegionalRecall.all_four` · *Geltung:* Endliche Summen lokaler Koinzidenzen mit linearer Auslese bzw. deren Eingangsbedingungen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Existenzbeispiel ohne Behauptung über Erwerb.

**KM-1044 · LAW · Lokaler Fixpunkttest**

> Ein boolescher Zustand ist genau bei richtiger Schwellenlage an jeder Zelle ein Fixpunkt.

*Lean:* `Research.RegionalRecall.fixed_iff` · *Geltung:* Deterministische Zustandsübergänge und feste Auslese bei unverändertem Hinweis. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Alle Zellen müssen den eigenen Zustand reproduzieren.

**KM-1045 · SUF · Beliebig lange Fortsetzung**

> Sind zwei aufeinanderfolgende Zustände gleich, ändern beliebig viele weitere gleiche Schritte den Zustand nicht.

*Lean:* `Research.RegionalRecall.fixed_future` · *Geltung:* Deterministische Zustandsübergänge und feste Auslese bei unverändertem Hinweis. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine vollständige Zustandsprüfung kann eine lange Simulation ersetzen.

**KM-1046 · SUF · Erhalt einer konkreten Antwort**

> Mit unverändertem Leser und Hinweis bleibt die Antwort aus einem Fixpunkt dauerhaft gleich.

*Lean:* `Research.RegionalRecall.recall_future` · *Geltung:* Deterministische Zustandsübergänge und feste Auslese bei unverändertem Hinweis. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Nur eine bereits richtige Antwort ist damit dauerhaft richtig.

**KM-1047 · IMP · Zusammengefallene Zustände**

> Gleiche Zwischenzustände führen unter gleicher Fortsetzung und Abfrage zu gleichen Antworten.

*Lean:* `Research.RegionalRecall.erased` · *Geltung:* Deterministische Zustandsübergänge und feste Auslese bei unverändertem Hinweis. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehr Wartezeit kann den verlorenen Unterschied nicht zurückholen.

**KM-1048 · NEC · Frühere Unterscheidbarkeit**

> Verschiedene spätere Antworten unter gleicher Abfrage verlangen verschiedene frühere Zustände.

*Lean:* `Research.RegionalRecall.distinguish` · *Geltung:* Deterministische Zustandsübergänge und feste Auslese bei unverändertem Hinweis. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein messbarer späterer Unterschied begrenzt den früheren Informationsverlust.

**KM-1049 · IMP · Trivialer stabiler Zustand**

> Eine konstante Abbildung liefert ab dem ersten Schritt für jede Eingabe denselben Zustand.

*Lean:* `Research.RegionalRecall.constant_fixed` · *Geltung:* Deterministische Zustandsübergänge und feste Auslese bei unverändertem Hinweis. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Stabilität genügt nicht für Gedächtnis.

**KM-1050 · LAW · Scharfe Reserve für einen Impuls**

> Die lokale Reserve ist genau dann gegeben, wenn jede Änderung der Eingangszahl um höchstens eins die richtige Aktivität erhält.

*Lean:* `Research.RegionalRecall.robust_iff` · *Geltung:* Ganzzahlige Eingangsanzahlen, positive Schwellen bzw. lokale Kosten aus Fehlern und knappen Abständen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Reserve enthält die korrekte ungestörte Vorhersage.

**KM-1051 · SUF · Robuster Zustand**

> Ein Zustand mit lokaler Reserve an jeder Zelle reproduziert sich bei einer Störung von höchstens einem Eingang je Zelle.

*Lean:* `Research.RegionalRecall.robust_state` · *Geltung:* Ganzzahlige Eingangsanzahlen, positive Schwellen bzw. lokale Kosten aus Fehlern und knappen Abständen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Quellenausfall kann mehrere Ziele betreffen.

**KM-1052 · LAW · Verschwindende Kalibrierungskosten**

> Viermal Fehlerzahl plus Zahl fehlender Reserven ist genau bei zwei Nullwerten null.

*Lean:* `Research.RegionalRecall.cost_zero` · *Geltung:* Ganzzahlige Eingangsanzahlen, positive Schwellen bzw. lokale Kosten aus Fehlern und knappen Abständen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Fehlerfreie Vorhersage und Reserve sind getrennte Größen.

**KM-1053 · NEC · Preis zusätzlicher Fehler**

> Bei nicht steigenden Kosten und mindestens einem neuen Fehler sinkt die Zahl fehlender Reserven um mindestens vier.

*Lean:* `Research.RegionalRecall.cost_tradeoff` · *Geltung:* Ganzzahlige Eingangsanzahlen, positive Schwellen bzw. lokale Kosten aus Fehlern und knappen Abständen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Gesamtkosten können einzelne Zunahmen verdecken.

**KM-1054 · SUF · Summierte Kalibrierungsgrenze**

> Wenn die Kosten an keiner Zelle steigen, steigt auch ihre Summe nicht.

*Lean:* `Research.RegionalRecall.calibration_bound` · *Geltung:* Ganzzahlige Eingangsanzahlen, positive Schwellen bzw. lokale Kosten aus Fehlern und knappen Abständen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage beschränkt sich auf die zur Kalibrierung benutzten Impulse.

**KM-1055 · SUF · Wiederholte beschränkte Störungen**

> Eine Reserve an allen Zellen erhält denselben Zustand bei beliebig vielen Schritten mit höchstens einer Eingangsänderung je Zelle und Schritt.

*Lean:* `Research.RegionalRecall.robust_future` · *Geltung:* Ganzzahlige Eingangsanzahlen, positive Schwellen bzw. lokale Kosten aus Fehlern und knappen Abständen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Versuch mit größeren Störungen geht über diese Garantie hinaus.

**KM-1056 · LAW · Erhalt der Impulszahl beim Tausch**

> Eine Permutation der Versuche erhält die Summe der Eingangsimpulse eines Kontakts.

*Lean:* `Research.RegionalRecall.equal_totals` · *Geltung:* Endliche Vertauschungen, gleich viele Kontakte je Ziel bzw. zwei gerichtete Trefferunterschiede. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleiche Gesamtzahl lässt veränderte Einzelzeitpunkte zu.

**KM-1057 · LAW · Beide Eingriffsrichtungen**

> Das Minimum der beiden gerichteten Trefferunterschiede ist genau dann positiv, wenn beide Unterschiede positiv sind.

*Lean:* `Research.RegionalRecall.both_positive` · *Geltung:* Endliche Vertauschungen, gleich viele Kontakte je Ziel bzw. zwei gerichtete Trefferunterschiede. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die zeitliche Rollenverteilung verlangt beide Richtungen.

**KM-1058 · IMP · Zusammengefasster Vorteil genügt nicht**

> Eine positive Summe beider Unterschiede ist mit einem negativen frühen Unterschied vereinbar.

*Lean:* `Research.RegionalRecall.pooled_insufficient` · *Geltung:* Endliche Vertauschungen, gleich viele Kontakte je Ziel bzw. zwei gerichtete Trefferunterschiede. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Große Späteffekte können einen gegensinnigen Früheffekt überdecken.

**KM-1059 · NEC · Grenze der gleich großen Eingriffe**

> Die Anzahl je Richtung kann höchstens das Minimum beider Kontaktzahlen erreichen und belegt doppelt höchstens das Gesamtbudget.

*Lean:* `Research.RegionalRecall.exchange_limit` · *Geltung:* Endliche Vertauschungen, gleich viele Kontakte je Ziel bzw. zwei gerichtete Trefferunterschiede. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G6 Generalisierung, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei vielen einseitigen Kontakten bleibt die Reichweite des Vergleichs begrenzt.

**KM-1060 · LAW · Grenze des Auslesens**

> Genau dann existiert eine korrekte Auslese, wenn gleiche Beobachtungen immer dasselbe Ziel verlangen.

*Lean:* `Research.Generalization.decoder_iff` · *Geltung:* Deterministische Abbildung mit nichtleerem Zieltyp. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vor einem Ausbau der Auslese Kollisionen der Eingänge zählen.

**KM-1061 · NEC · Ansichten und Identität**

> Ein Objekt lässt sich aus allen kodierten Ansichten genau dann rekonstruieren, wenn verschiedene Objekte keine Codes teilen.

*Lean:* `Research.Generalization.all_views_iff` · *Geltung:* Nichtleere Objektmenge und beliebige deterministische Darstellung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-1060 · *Status:* bewiesen

*NERVA:* Gleiche Antworten auf Ansichten nur zusammen mit der Trennbarkeit bewerten.

**KM-1062 · LAW · Verschiebung benachbarter Rezeptoren**

> Gemeinsame Verschiebung zweier Punkte erhält ihren relativen Abstand als Vektor.

*Lean:* `Research.Generalization.offset_translation` · *Geltung:* Ganzzahlige Ebene ohne Beschnitt. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei fester relativer Verdrahtung ist Positionstransfer bereits angelegt.

**KM-1063 · IMP · Unbestimmte neue Ansicht**

> Zwei binäre Leser können auf den gesamten Erfahrungen übereinstimmen und sich bei einem ungesehenen Eingang widersprechen.

*Lean:* `Research.Generalization.missing_view` · *Geltung:* Beliebige Leser ohne weitere Strukturannahmen. · *Annahmen:* — · *Ziele:* G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine neue Darstellung getrennt prüfen.

**KM-1064 · LAW · Äquivalenz aus zeitlichen Paaren**

> Gleichheit auf jedem Paar ist äquivalent zu Gleichheit auf der erzeugten Äquivalenzrelation.

*Lean:* `Research.Generalization.TemporalAbstraction.extends_to_paths` · *Geltung:* Beliebiger Code mit exakter Gleichheit. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unterscheiden, ob eine Ähnlichkeit oder eine strikte Gleichsetzung gefordert wird.

**KM-1065 · IMP · Falsche zeitliche Brücke**

> Eine einzige falsche Verbindung zweier über Paare erreichbarer Gruppen erzwingt identische Codes, sofern jedes Paar gleich kodiert wird.

*Lean:* `Research.Generalization.TemporalAbstraction.bridge_forces_collision` · *Geltung:* Exakte Invarianz auf allen vorgegebenen Paaren. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-1064 · *Status:* bewiesen

*NERVA:* Zeitliche Vertauschung als Kontrolle verwenden.

**KM-1066 · IMP · Verlust der Reihenfolge**

> Die Summe zweier Impulse hat bei beiden Reihenfolgen dieselbe Auslese.

*Lean:* `Research.Generalization.TemporalAbstraction.sum_forgets_order` · *Geltung:* Kommutative additive Speicherung. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beide Anordnungen der Hinweise prüfen.

**KM-1067 · LAW · Konkurrenz normalisierter Zellen**

> Der strikte Rang zweier Antworten ist durch Kreuzmultiplikation mit den beiden Gewichtsnormen bestimmt.

*Lean:* `Research.Generalization.RepresentationFormation.winner_iff` · *Geltung:* Positive Normen und derselbe Eingang. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Vorzeichen des Abstands kontrolliert den Gewinner.

**KM-1068 · LAW · Kosten der zweiten Ansicht**

> Ein zusätzlicher positiver orthogonaler Eingang erhöht die zweite Antwort über null und senkt die alte normierte Antwort.

*Lean:* `Research.Generalization.RepresentationFormation.transfer_cost` · *Geltung:* Zwei positive orthogonale Komponenten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein zusammengefasster Kontakt kann beim Abruf der ersten Ansicht scheitern.

**KM-1069 · NEC · Gemeinsame Akzeptanzgrenze**

> Für zwei orthogonale Ansichten muss das Doppelte des Quadrats der gemeinsamen Mindestantwort höchstens eins sein.

*Lean:* `Research.Generalization.RepresentationFormation.simultaneous_threshold_bound` · *Geltung:* Nichtnegative Schwelle und eine normierte Zweiachsenprojektion. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei hohen Schwellen getrennte Zellen vergleichen.

**KM-1070 · IMP · Identische Richtung**

> Eine positive Skalierung beider Gewichte lässt die normierte Antwort unverändert.

*Lean:* `Research.Generalization.RepresentationFormation.collapse_on_shared_ray` · *Geltung:* Zweiachsige reelle Projektion. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Mehr Kontaktmasse allein trennt keine Richtungen.

**KM-1071 · LAW · Bedingung exakter Vorhersage**

> Eine gemeinsame Vorhersage aus Geschichte und Handlung existiert genau bei identischen Folgen für ununterscheidbare Geschichten und gleiche Handlung.

*Lean:* `Research.Generalization.PredictiveDynamics.exact_forecast_iff` · *Geltung:* Deterministischer Schritt mit nichtleerem Ergebnistyp. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-1060 · *Status:* bewiesen

*NERVA:* Die Ausführung kann trotz gleicher Absicht verschieden ausfallen.

**KM-1072 · NEC · Grenze des Vorhersagefehlers**

> Sind zwei mögliche Folgen weiter als zwei Fehlerradien voneinander entfernt, verletzt jede gemeinsame Vorhersage mindestens eine Schranke.

*Lean:* `Research.Generalization.PredictiveDynamics.ambiguity_radius` · *Geltung:* Metrische Distanz im Ergebnisraum. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verdeckte Störungen benötigen zusätzliche Beobachtung.

**KM-1073 · NEC · Mindestzahl von Absichtsspuren**

> Eine zuverlässige Wiederholung jeder Absicht benötigt mindestens so viele unterscheidbare Gedächtniszustände wie Absichten.

*Lean:* `Research.Generalization.ActionMemory.retry_capacity` · *Geltung:* Endliche Mengen und Rekonstruktion aus der Spur allein. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G8 Selektives Arbeitsgedächtnis, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ausführung und noch offene Absicht getrennt beobachten.

**KM-1074 · IMP · Verlorene Absicht nach Umkehr**

> Wenn die Gegenhandlung zwei verschiedene erforderliche Fortsetzungen zusammenfallen lässt, ist exakte Fortsetzung unmöglich.

*Lean:* `Research.Generalization.ActionMemory.overwrite_obstruction` · *Geltung:* Deterministische Auslese nach Überschreiben des einzigen Kurzzeitzustands. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G8 Selektives Arbeitsgedächtnis, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Während der Gegenhandlung die ausstehende Wirkung erhalten.

**KM-1075 · LAW · Wann Umkehren hilft**

> Umkehr und Wiederholung korrigieren einen falschen Impuls genau bei additiv entgegengesetzter Gegenwirkung.

*Lean:* `Research.Generalization.ErrorCorrection.cancel_retry_iff` · *Geltung:* Additive kommutative Gruppe mit zustandsunabhängigen Wirkungen. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Im Terminal muss die tatsächliche Wiederherstellung geprüft werden.

**KM-1076 · LAW · Reichweite einer Korrektur**

> Jeder Einzelfehler ist durch eine Gegenhandlung und Wiederholung korrigierbar genau bei Abschluss der erreichbaren Wirkungen unter Negation.

*Lean:* `Research.Generalization.ErrorCorrection.universal_inverse_iff` · *Geltung:* Additives Wirkungsmodell ohne Randbedingungen. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* KM-1075 · *Status:* bewiesen

*NERVA:* Auch nicht beobachtete Ersetzungen testen.

**KM-1077 · LAW · Trennbarkeit der Wirkungen**

> Eine einheitliche Schwelle trennt alle Fälle genau bei einer Lücke zwischen stärkster falscher und schwächster richtiger Übereinstimmung.

*Lean:* `Research.Generalization.ErrorCorrection.threshold_exists_iff` · *Geltung:* Erreichte Extremwerte und Akzeptanz ab der Schwelle. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine einzelne Schwelle kann gekreuzte Werte nicht reparieren.

**KM-1078 · LAW · Reserve über mehrere Lernschritte**

> Strikte Auswahl für alle erlaubten Änderungen ist genau dann garantiert, wenn die Summe ihrer oberen Grenzen kleiner als die Reserve ist.

*Lean:* `Research.Generalization.MemoryConsolidation.safe_iff` · *Geltung:* Additive reale Änderungen mit gleichzeitig erreichbaren Schranken. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den Abstand zum stärksten Konkurrenten über Lernblöcke messen.

**KM-1079 · IMP · Keine unbegrenzte Garantie aus kleinen Schritten**

> Jede feste positive Änderungsgrenze überschreitet nach genügend vielen Schritten eine endliche Reserve.

*Lean:* `Research.Generalization.MemoryConsolidation.no_uniform_horizon` · *Geltung:* Beliebig lange Folgen im Modell additiver Drift. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-1078 · *Status:* bewiesen

*NERVA:* Ein bestandener zweiter Block belegt keinen dauerhaften Erhalt.

**KM-1080 · IMP · Unveränderte alte Antwort**

> Eine gleichbleibende Antwort kann durch Zuwachs des Konkurrenten ihren strikten Vorsprung verlieren.

*Lean:* `Research.Generalization.MemoryConsolidation.protected_winner_can_lose` · *Geltung:* Zwei skalare Antworten mit anfangs einer Einheit Abstand. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gewichtserhalt und Verhalten getrennt messen.

**KM-1081 · LAW · Erreichbarer Zwischenzustand**

> Eine zusammengesetzte Spur erreicht das Ziel genau bei einem erreichbaren Zwischenzustand, aus dem die zweite Spur zum Ziel führt.

*Lean:* `Research.Generalization.CompositionalLearning.chain_iff` · *Geltung:* Listen partieller deterministischer Schritte. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die zweite Fähigkeit auch im Endzustand der ersten prüfen.

**KM-1082 · IMP · Verbrauchte Voraussetzung**

> Eine einzeln ausführbare Spur kann eine Voraussetzung ihrer nächsten Ausführung verbrauchen.

*Lean:* `Research.Generalization.CompositionalLearning.individually_available_not_composable` · *Geltung:* Verbrauch eines booleschen Zustands. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Unabhängige Einzeltests genügen nicht.

**KM-1083 · NEC · Eindeutiger Nachfolger**

> Ein deterministischer Nachfolger ohne Kontext genügt genau bei eindeutiger Fortsetzung jedes Quellereignisses.

*Lean:* `Research.Generalization.CompositionalLearning.successor_iff` · *Geltung:* Nichtleerer Aktionstyp und beobachtete Übergänge. · *Annahmen:* — · *Ziele:* G3 Assoziation, G7 Rekombination · *Hängt ab von:* KM-1060 · *Status:* bewiesen

*NERVA:* Befehle mit gemeinsamem Anfang sind ein eigener Test.

**KM-1084 · LAW · Trennung einer gemeinsamen Ursache**

> Die beiden passiv gleichen Modelle unterscheiden sich genau bei einem vom Hintergrund abweichenden Impuls.

*Lean:* `Research.Generalization.CausalLearning.intervention_separates_iff` · *Geltung:* Boolesche Kopie und gemeinsame Ursache. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ausführung und Rückmeldung unabhängig stören.

**KM-1085 · LAW · Kontext eines Eingriffs**

> Ein Unterbrechungseffekt bleibt zwischen zwei Bedingungen gleich genau bei verschwindender Wechselwirkung.

*Lean:* `Research.Generalization.CausalLearning.cut_transport_iff` · *Geltung:* Vier reelle Antworten im vollständigen Versuchsplan. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Einzelausfälle über mehrere Kontexte prüfen.

**KM-1086 · IMP · Redundante Signalwege**

> Beide einzelnen Unterbrechungen bleiben ohne Effekt, die gemeinsame Unterbrechung ändert die Antwort.

*Lean:* `Research.Generalization.CausalLearning.silent_single_cuts` · *Geltung:* Zwei alternativ genügende binäre Eingänge. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein wirkungsloser Eingriff beweist keine Entbehrlichkeit.

**KM-1087 · SUF · Robuster Unterschied**

> Übersteigt der gemessene Abstand die Schranke der Stördifferenz, ist das Vorzeichen der bereinigten Differenz festgelegt.

*Lean:* `Research.Generalization.CausalLearning.matched_sign` · *Geltung:* Additive Fehler mit bekannter Differenzschranke. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ungleiche Kontaktzahlen als Unsicherheit dokumentieren.

**KM-1088 · IMP · Strikte Vergröberung**

> Eine strikte Vergröberung erlaubt keine verlustfreie Rekonstruktion der unteren Darstellung.

*Lean:* `Research.Generalization.EmergentHierarchy.cannot_recover` · *Geltung:* Mindestens ein verschmolzenes Paar und deterministische Auslese. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zusätzliche Detailaufgaben nach der Abstraktion prüfen.

**KM-1089 · LAW · Kette strikter Ebenen**

> Zwei aufeinanderfolgende strikte Vergröberungen ergeben eine strikte Vergröberung.

*Lean:* `Research.Generalization.EmergentHierarchy.transitive` · *Geltung:* Gemeinsame Eingangsmenge und faktorisierende Abbildungen. · *Annahmen:* — · *Ziele:* G10 Hierarchische Repräsentationen, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Hierarchie an tatsächlich unterscheidbaren Paaren prüfen.

**KM-1090 · IMP · Verlorene zweite Eigenschaft**

> Eine Projektion auf die erste von zwei unabhängigen binären Eigenschaften verrät die zweite nicht vollständig.

*Lean:* `Research.Generalization.EmergentHierarchy.lost_facet` · *Geltung:* Vollständiges boolesches Produkt. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G11 Abstraktion und Konzeptbildung · *Hängt ab von:* KM-1060 · *Status:* bewiesen

*NERVA:* Zurückgehaltene Kreuzungen beider Eigenschaften prüfen.

**KM-1091 · NEC · Symmetriehindernis**

> Eine Symmetrie des Anfangszustands bleibt erhalten, wenn jeder angetriebene Schritt mit der Vertauschung kommutiert.

*Lean:* `Research.Generalization.Specialization.swap_preserved` · *Geltung:* Deterministische Schritte und identische Eingabefolge. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Spezialisierung erfordert einen Bruch mindestens einer Voraussetzung.

**KM-1092 · SUF · Robuste Gegenpräferenz**

> Entgegengesetzte Präferenzen überleben Fehler kleiner als beide Reserven.

*Lean:* `Research.Generalization.Specialization.preference_stable` · *Geltung:* Beschränkte additive Störungen. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Präferenzstärke auf unabhängigen Reizen messen.

**KM-1093 · LAW · Zeitfenster der Erholung**

> Doppelte Verstärkung reicht genau im halboffenen Bereich von der halben bis zur ganzen Schwelle für eine selektive erste Antwort.

*Lean:* `Research.Generalization.SignalStability.selective_window` · *Geltung:* Skalares Eingangssignal und noch nicht erholte Folgeantwort. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Frühe und späte Antworten getrennt protokollieren.

**KM-1094 · LAW · Übertragung und Dämpfung**

> Eine konstante Verstärkung trägt den Reiz und dämpft die Rückwirkung genau dann, wenn Schwelle mal Rückkopplung kleiner als die Reizstärke ist.

*Lean:* `Research.Generalization.SignalStability.constant_feasible_iff` · *Geltung:* Positive Reizstärke und Rückkopplung bei nichtnegativer Schwelle. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Reiz und Nachlauf gemeinsam für die Urteilsbildung verwenden.

**KM-1095 · NEC · Wachsende Eingangsanzahl**

> Bei festem positivem Einzelgewicht übersteigt die Summe für geeigneten Grad eins.

*Lean:* `Research.Generalization.SignalStability.degree_growth_limit` · *Geltung:* Unbeschränkter Grad und uniforme Gewichte. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei Wachstum auch die Eingangsmasse erfassen.

**KM-1096 · IMP · Verspätete Rückkopplung**

> Ein Faktor von 0,6 wird nach vollständiger Erholung auf 1,2 verstärkt.

*Lean:* `Research.Generalization.SignalStability.delayed_return_defeats_recovery` · *Geltung:* Verdopplung am Ende der lokalen Wartezeit. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Sperre allein beweist kein Abklingen.

**KM-1097 · LAW · Vergleich konkurrierender Wirkungen**

> Oberhalb der Schwelle entscheidet der strikte Rang, ob die richtige Wirkung akzeptiert und ihr Rivale verworfen wird.

*Lean:* `Research.Generalization.EffectCompetition.reciprocal_iff` · *Geltung:* Zwei Übereinstimmungen und Schwelle auf der richtigen Antwort. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Konkurrenz bei identischem Lernzustand unterbrechen.

**KM-1098 · IMP · Gekreuzte Messintervalle**

> Ab 0,994 für eine falsche und bis 0,987 für eine richtige Wirkung gibt es keine trennende Einzelschwelle.

*Lean:* `Research.Generalization.EffectCompetition.crossed_intervals` · *Geltung:* Reelle Werte innerhalb dieser Schranken. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* KM-1077 · *Status:* bewiesen

*NERVA:* Die Debian-Messwerte in der gesonderten Validierung prüfen.

**KM-1099 · IMP · Schleife aus Korrektur und Wiederholung**

> Zwei verschiedene Zustände mit wechselseitigem Übergang erreichen in keiner solchen Zweierfolge einen Ruhezustand.

*Lean:* `Research.Generalization.EffectCompetition.cycle_excludes_rest` · *Geltung:* Deterministischer Schritt mit vollständiger Rückkehr. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Wiederholte falsche Löschungen und nachlassende Aktivität unterscheiden.

**KM-1100 · NEC · Löschen eines falschen Präfixes**

> Eine richtige Endzeile nach dem falschen ersten Zeichen muss mindestens eine Löschung enthalten.

*Lean:* `Research.Tissue.substitution_requires_erasure` · *Geltung:* Einfügen und Löschen des letzten Zeichens vor Abgabe. · *Annahmen:* — · *Ziele:* G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine bloße Wiederholung genügt nur bei Auslassung.

**KM-1101 · LAW · Enthemmung**

> Verringerter Eingang kann über ein nachfolgendes negatives Vorzeichen den Ausgang erhöhen.

*Lean:* `Research.Tissue.composed_disinhibition` · *Geltung:* Zwei gekoppelte skalare Signale mit hemmender zweiter Stufe. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vorzeichen des betroffenen Weges beachten.

**KM-1102 · LAW · Geteiltes Ressourcenbudget**

> Beide Mindestbelegungen sind genau dann möglich, wenn ihre Summe ins Budget passt.

*Lean:* `Research.Tissue.simultaneous_demands_iff` · *Geltung:* Zwei nichtnegative Anforderungen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erhalt und Neuerwerb gemeinsam testen.

**KM-1103 · SUF · Verlustfreier Neustart**

> Exakte Wiederherstellung genügt für identische Fortsetzung und Endzustand.

*Lean:* `Research.Tissue.faithful_checkpoint` · *Geltung:* Vollständiger deterministischer Zustand und gleiche Folgeeingänge. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Checkpoints durch Wiederholung prüfen.

**KM-1104 · IMP · Verzweigte Rückkopplung**

> Im dreizelligen Beispiel wächst eine uniforme Aktivität pro Schritt mit Faktor sechs Fünftel.

*Lean:* `Research.Tissue.branching_uniform_growth` · *Geltung:* Zwei Eingänge je Empfänger mit Gewicht drei Fünftel. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Betrachtung einzelner Schleifen genügt nicht.

**KM-1105 · LAW · Rang bei Projektion**

> Positive Budgetprojektion erhält die strikte Rangordnung einer Eingangszeile.

*Lean:* `Research.Tissue.projection_preserves_relative_priority` · *Geltung:* Von der gesamten Zeile abhängige positive Skalierung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Reihenfolge der alten Kontakte bleibt bei der Projektion erhalten.

**KM-1106 · IMP · Gruppengröße und Wirkung**

> Gleich große Quellengruppen können verschiedene Projektionsbeiträge liefern.

*Lean:* `Research.Tissue.size_matched_counterexample` · *Geltung:* Gleiche Gewichte bei unterschiedlicher Quellenaktivität. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Aktivität und Kontaktlast der Kontrolle abgleichen.

**KM-1107 · SUF · Teilweise Freisetzung**

> Rest und summierte Freisetzung sind durch Anfangsrest und aufsummierte Erholungszeit in Einheiten der Erholungskonstante beschränkt.

*Lean:* `Research.Tissue.partial_release_budget` · *Geltung:* Gültige nichtnegative Intervalle und Teilfreisetzungen zwischen null und eins. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schnelle Serien und Einzelreize vergleichen.

**KM-1108 · SUF · Wechselnde Zeilenschranken**

> Die Aktivität bleibt durch Anfangsgrenze mal eine Potenz der gemeinsamen Zeilenschranke beschränkt.

*Lean:* `Research.Tissue.switched_decay` · *Geltung:* Endliches ungetriebenes lineares System mit nichtnegativer Schranke. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Für eine Schranke unter eins folgt Abklingen.

**KM-1109 · IMP · Selbstbestätigung**

> Wiederholter Abruf einer falschen Zuordnung kann diese als neue Zuordnung bestätigen.

*Lean:* `Research.Tissue.ViewLearning.repeated_recall_can_preserve_a_wrong_assignment` · *Geltung:* Zwei übereinstimmende Abrufe eines bestätigten Vorgängers. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Direkte Evidenz getrennt erfassen.

**KM-1110 · LAW · Stetiger Zugang**

> Der Zugangsanteil jeder Quelle ist auch am Rand der Abdeckung stetig.

*Lean:* `Research.Tissue.DevelopmentField.access_continuous` · *Geltung:* Endliche Familie kompakter quadratischer Profile im reellen Raum mit drei Koordinaten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Sprünge einer Vergabe von Unstetigkeiten des Feldes unterscheiden.

**KM-1111 · LAW · Reichweite einer Quelle**

> Der Zugang ist genau im offenen Ball mit dem Radius der Quelle positiv.

*Lean:* `Research.Tissue.DevelopmentField.access_iff` · *Geltung:* Positiver Radius und Normierung durch das Maximum von eins und der Profilsumme. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* An der äußeren Grenze kann die Quelle keine neue Verbindung finanzieren.

**KM-1112 · LAW · Zugangsmasse**

> Die Summe der Anteile ist das Minimum von eins und der unnormierten Profilsumme.

*Lean:* `Research.Tissue.DevelopmentField.total_access` · *Geltung:* Endlich viele Quellen und reelle Rechnung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Restmasse bezeichnet einen Versuch ohne ausgewählte Quelle.

**KM-1113 · LAW · Vollständige Abdeckung**

> Alle Versuche wählen eine Quelle genau bei einer Profilsumme von mindestens eins.

*Lean:* `Research.Tissue.DevelopmentField.full_coverage_iff` · *Geltung:* Normierte Anteile vor der Prüfung des Vorrats. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1112 · *Status:* bewiesen

*NERVA:* Unerreichbarkeit und Erschöpfung getrennt protokollieren.

**KM-1114 · SUF · Überlagerung ohne Versorgungsgefälle**

> Bei voller Abdeckung und gleicher bedingter Bedienungsrate bleibt die Gesamtrate räumlich konstant.

*Lean:* `Research.Tissue.DevelopmentField.equal_service` · *Geltung:* Lineare Mischung der Zugangsanteile mit identischen Faktoren. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1113 · *Status:* bewiesen

*NERVA:* Eine unterschiedliche Nähe zu Quellen allein erzwingt keine Spezialisierung.

**KM-1115 · LAW · Wann die Nähe hilft**

> Mehr Zugang zur ersten von zwei Quellen erhöht die gemischte Bedienungsrate genau bei höherer Bedienungsrate dieser Quelle.

*Lean:* `Research.Tissue.DevelopmentField.gradient_iff` · *Geltung:* Vollständige Abdeckung und zwei ortsunabhängig gehaltene Faktoren. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die gemeinsame Nachfrage kann den Vorteil einer Quelle verändern.

**KM-1116 · SUF · Abdeckung im Gewebewürfel**

> Die beiden Profile mit Radius zehn und Zentren bei x gleich ±3 erreichen auf dem ganzen Würfel der Kantenlänge sieben zusammen mindestens eins.

*Lean:* `Research.Tissue.DevelopmentField.cube_coverage` · *Geltung:* Zentrierter Würfel und reelle Koordinaten. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Im Spiegelversuch ist eine fehlende Quelle keine erwartete Ursache von Ablehnungen.

**KM-1117 · LAW · Kapazitätsgrenze über beliebige Folgen**

> Der Vorrat bleibt bei beliebiger Nachfrage unter oder auf der Kapazitätsgrenze.

*Lean:* `Research.Tissue.GrowthBudget.stock_bounded` · *Geltung:* Ganzzahlige Kontingente und zulässiger Anfangsbestand. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Vorrat an einer Quelle kann lokal begrenzt bleiben.

**KM-1118 · LAW · Exakte Bilanz des Wachstums**

> Erfüllte Anträge und Endbestand summieren sich zu Anfangsbestand und tatsächlich gutgeschriebener Nachfüllung.

*Lean:* `Research.Tissue.GrowthBudget.conservation` · *Geltung:* Ganzzahliger Einzelvorrat mit Kappung nach jedem Schritt. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Jede erfolgreiche Ersetzung verursacht eine Buchung.

**KM-1119 · NEC · Ausgaben bis zum letzten Fenster**

> Die Ausgaben über n Fenster überschreiten den Anfangsbestand plus die Nachfüllung in den höchstens n minus eins Zwischenräumen nicht.

*Lean:* `Research.Tissue.GrowthBudget.horizon_bound` · *Geltung:* Konstante ganzzahlige Nachfüllrate je Fenster. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Liefert eine obere Grenze für neue Kontakte im Versuch.

**KM-1120 · LAW · Rückwärts berechnete Mindestreserve**

> Alle Anträge gelingen genau dann, wenn der Anfangsbestand den rekursiven Bedarf deckt und die Kapazität für jeden späteren Restbedarf reicht.

*Lean:* `Research.Tissue.GrowthBudget.all_served_iff` · *Geltung:* Feste Antragsfolge einer Quelle mit begrenzter Nachfüllung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Verteilung der Nachfrage über die Zeit ist entscheidend.

**KM-1121 · IMP · Gleiche Nachfrage mit unterschiedlichem Ausgang**

> Zwei Folgen mit sieben Anträgen in vier Fenstern erlauben bei gleichem Vorrat fünf beziehungsweise sieben erfolgreiche Ersetzungen.

*Lean:* `Research.Tissue.GrowthBudget.burst_counterexample` · *Geltung:* Kapazität vier und Nachfüllrate eins. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Gesamtzahl der Beispiele reicht als Maß für Lerngelegenheiten nicht aus.

**KM-1122 · LAW · Zusammenfassen leerer Intervalle**

> Zwei Nachfüllungen ohne Nachfrage wirken wie eine Nachfüllung mit der summierten Rate.

*Lean:* `Research.Tissue.GrowthBudget.combine_idle` · *Geltung:* Gleiche Kapazität und kein Verbrauch. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Leere Lernfenster dürfen bis zur nächsten Aktivität zusammengefasst werden.

**KM-1123 · IMP · Lokale Knappheit bei globalem Überschuss**

> Eine räumlich einseitige Nachfrage kann trotz ausreichender Gesamtkapazität scheitern.

*Lean:* `Research.Tissue.GrowthBudget.local_bottleneck` · *Geltung:* Zwei Quellen ohne zweiten Versuch. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleich große Vorräte im Gesamtgewebe schließen örtliche Konkurrenz nicht aus.

**KM-1124 · LAW · Rückweg aus einer neuen Schicht**

> Jede Zelle erreicht das alte Gewebe genau dann, wenn jede nichtleere Teilmenge der neuen Zellen mindestens eine ausgehende Kante nach außen hat.

*Lean:* `Research.Tissue.ReturnPath.return_iff` · *Geltung:* Beliebiger gerichteter Graph und endliche Wege. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Gesamtzahl der Rückkontakte reicht zur Beurteilung einer Schicht nicht aus.

**KM-1125 · NEC · Anschluss ohne Rückwirkung**

> Ohne gerichtete Kante von neu nach alt erreicht keine neue Zelle das alte Gewebe über Synapsen.

*Lean:* `Research.Tissue.ReturnPath.no_return` · *Geltung:* Feste Momentaufnahme der Kantenrelation. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eingänge neuer Zellen getrennt von Rückwegen prüfen.

**KM-1126 · SUF · Direkte Rückgabe**

> Ein direkter Rückkontakt je neuer Zelle reicht zur Erreichbarkeit des alten Gewebes.

*Lean:* `Research.Tissue.ReturnPath.direct_sufficient` · *Geltung:* Gerichteter Graph ohne Schwellenmodell. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Dies ist keine Garantie für wirksame Impulse.

**KM-1127 · IMP · Indirekter Anschluss**

> Alle Knoten können die ursprüngliche Zelle erreichen, auch wenn ein Knoten keine direkte Kante zu ihr besitzt.

*Lean:* `Research.Tissue.ReturnPath.indirect_example` · *Geltung:* Gerichtete Vorgängerkette der natürlichen Zahlen. · *Annahmen:* — · *Ziele:* G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1126 · *Status:* bewiesen

*NERVA:* Indirekte Verbindungen dürfen bei der Messung nicht verloren gehen.

**KM-1128 · IMP · Beeinflussung über einen gemeinsamen Vorrat**

> Die Belegung der letzten Einheit durch einen Konkurrenten verändert die Vergabe an eine alte Zelle.

*Lean:* `Research.Tissue.ReturnPath.budget_coupling` · *Geltung:* Ein Restplatz und priorisierte Vergabe. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Eingriff nach dem Lernen misst keine Konkurrenz während der Entwicklung.

**KM-1129 · LAW · Rangwechsel bei später Aktivierung**

> Eine Antwort gewinnt genau dann, wenn der frühe Vorsprung den zusätzlichen Nettogewinn des Rivalen übertrifft.

*Lean:* `Research.Tissue.EffectOnset.late_win_iff` · *Geltung:* Disjunkte Mengen früh und erstmals spät aktiver Zellen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Spätere Aktivität kann eine zunächst passende Wirkung verdecken.

**KM-1130 · SUF · Schutz durch frühen Vorsprung**

> Ein Vorsprung über der Zahl neu hinzukommender Zellen schützt den strikten Rang.

*Lean:* `Research.Tissue.EffectOnset.protected_margin` · *Geltung:* Binäre Antwortmengen und ein Rivale. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-1129 · *Status:* bewiesen

*NERVA:* Liefert eine hinreichende Schranke ohne Kenntnis der neuen Zellpräferenzen.

**KM-1131 · IMP · Sättigung zerstört den Rang**

> Eine Aktivität, die zwei gleich große Muster vollständig umfasst, kann keines von ihnen strikt bevorzugen.

*Lean:* `Research.Tissue.EffectOnset.saturation_tie` · *Geltung:* Ungewichtete Schnittgrößen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Hohe Aktivität allein ist kein Erfolg.

**KM-1132 · IMP · Verlust bei monotoner Ausbreitung**

> Schon die zweite aktive Zelle kann einen korrekten Abruf in einen Gleichstand verwandeln.

*Lean:* `Research.Tissue.EffectOnset.spreading_loss` · *Geltung:* Zwei verschiedene einelementige Muster. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kurze und lange Beobachtungsfenster getrennt testen.

**KM-1133 · NEC · Erste mögliche Ankunft**

> Vor Ablauf der doppelten Mindestverzögerung hat jeder bereits angekommene nichtleere kausale Weg genau einen Schritt.

*Lean:* `Research.Tissue.EffectOnset.one_hop` · *Geltung:* Einheitliche positive untere Latenzschranke je Kante und Bezug auf den neuen Impuls. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Restaktivität früherer Fenster braucht eine Auslassungskontrolle.

**KM-1134 · SUF · Auslassung mit gleicher Überdeckung**

> Tragen auch ohne Impuls aktive Antwortzellen gleich viel zu beiden Mustern bei, bleibt ihr Rang nach Entfernen dieses Anteils bestehen.

*Lean:* `Research.Tissue.EffectOnset.omission_rank` · *Geltung:* Zwei binäre Antwortmengen aus gleichem Ausgangszustand. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G12 Kausaler Wissenserwerb · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Für jeden Rivalen separat prüfen, ob Restaktivität die Auswertung beeinflusst.

**KM-1135 · LAW · Rekonstruktion über die Zeit**

> Die Summe der adressierten Änderungen und des ersten Bildes ergibt jedes spätere Bild.

*Lean:* `Research.Perception.InformationPreservation.recover` · *Geltung:* Ganzzahlige Pegel und vollständig erfasste Bildfolge. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Rekonstruktion bis zur ersten Synapse prüfen.

**KM-1136 · LAW · Mehrdeutige Adaptation**

> Zwei Ereignisfolgen stimmen genau bei zeitlich konstantem Unterschied je Adresse überein.

*Lean:* `Research.Perception.InformationPreservation.equal_events_iff` · *Geltung:* Fester Adressraum mit ganzzahligen Pegeln. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G10 Hierarchische Repräsentationen · *Hängt ab von:* KM-1135 · *Status:* bewiesen

*NERVA:* Ein konstanter Bildteil bleibt einem reinen Änderungsempfänger verborgen.

**KM-1137 · SUF · Vollständige sensorische Aufzeichnung**

> Anfangsbild und identische Änderungen erzwingen identische Pegel zu allen Zeitpunkten.

*Lean:* `Research.Perception.InformationPreservation.stream_injective` · *Geltung:* Vollständige Aufzeichnung ohne Schwellenbildung. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1136 · *Status:* bewiesen

*NERVA:* Die Archivgrenze von der neuronalen Weiterleitung trennen.

**KM-1138 · IMP · Verlust bei Mittelung**

> Eine ganzzahlige Mittelung über drei Farbkanäle kann sowohl einen Farbwechsel als auch einen Einzelschritt verbergen.

*Lean:* `Research.Perception.InformationPreservation.colour_collision` · *Geltung:* Drei ganzzahlige Kanäle mit Abrundung. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Farbe und kleine Änderungen vor der Konvergenz erhalten.

**KM-1139 · LAW · Reststrom bei lateraler Hemmung**

> Ein positiver Zentralreiz behält mindestens ein Fünfundzwanzigstel seiner Stärke und wird höchstens unverändert weitergereicht.

*Lean:* `Research.Perception.ReceptiveFieldDevelopment.graded` · *Geltung:* Nichtnegatives Umfeld bis eins und lateraler Faktor 24/25. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Ausfall nach der Schwelle kann trotz positiver Einzelströme auftreten.

**KM-1140 · SUF · Beschränkte lokale Lernschritte**

> Eine konvexe Aktualisierung bleibt zwischen einer Hälfte und drei Hälften.

*Lean:* `Research.Perception.ReceptiveFieldDevelopment.contact_bound` · *Geltung:* Ausgangswert und Ziel im Intervall und Lernanteil zwischen null und eins. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schnelle und langsame Änderung getrennt prüfen.

**KM-1141 · IMP · Mehrdeutige Stromsumme**

> Verschiedene positive Paare liefern bei gleichem Umfeld exakt dieselbe Summe.

*Lean:* `Research.Perception.ReceptiveFieldDevelopment.convergence_collision` · *Geltung:* Zwei lineare Zentrumströme am selben Ziel. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Adressierte Reize vor und nach ihrer Zusammenführung vergleichen.

**KM-1142 · LAW · Grenze der Verstärkung**

> Verstärkung tritt genau dann ein, wenn das Dreizehnfache der Spannung das Zweiunddreißigfache der Spur übersteigt.

*Lean:* `Research.Perception.InhibitoryDynamics.amplifies_iff` · *Geltung:* Positives Feld und nichtnegative Spur bei festgelegten Koeffizienten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den Einfluss der Vorgeschichte vom Ortsfaktor trennen.

**KM-1143 · LAW · Lokale Verstärkungsgrenze**

> Die Verstärkung ist positiv und höchstens 33/20.

*Lean:* `Research.Perception.InhibitoryDynamics.gain_bounds` · *Geltung:* Feld und Spannung zwischen null und eins und nichtnegative Spur. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begrenzt einen lokalen Faktor ohne Stabilitätszusage für das Netz.

**KM-1144 · LAW · Regulation durch jüngste Aktivität**

> Mehr Spur senkt bei gleicher Spannung die Verstärkung strikt.

*Lean:* `Research.Perception.InhibitoryDynamics.trace_suppresses` · *Geltung:* Positives Feld sowie nichtnegative Spannung und Spuren. · *Annahmen:* — · *Ziele:* G0 Stabilität, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Reizpaare mit verschiedenen Pausen prüfen.

**KM-1145 · LAW · Trennendes Zeitfenster**

> Die aktiven Mengen unterscheiden sich genau dann, wenn eine Zellankunft die Grenze einhält und die entsprechende andere sie überschreitet.

*Lean:* `Research.Perception.TemporalSelectivity.distinct_iff` · *Geltung:* Endliche erste Ankunft je Zelle für beide Reize. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleiche Grenze für beide Alternativen verwenden.

**KM-1146 · SUF · Erste Ankunft aus allen Fenstern**

> Übereinstimmende kumulative Antworten für alle Horizonte bestimmen identische erste Ankunftszeiten.

*Lean:* `Research.Perception.TemporalSelectivity.all_horizons_injective` · *Geltung:* Diskrete erste Zeiten und beobachtbare Zellidentitäten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitliche Information kann in einem einzelnen Fenster fehlen.

**KM-1147 · IMP · Auslöschung der Reihenfolge**

> Zwei vertauschte Ankünfte sind im ersten Fenster unterscheidbar und im zweiten gleich.

*Lean:* `Research.Perception.TemporalSelectivity.horizon_collision` · *Geltung:* Zwei Zellen und zwei Zeitpunkte. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeitlicher Vergleich bleibt auch bei gleicher Gesamtaktivität nötig.

**KM-1148 · LAW · Abstand nach einer Pause**

> Der Abstand der schnellen und langsamen Gewichte wird mit 105/128 multipliziert.

*Lean:* `Research.Perception.MemoryConsolidationDynamics.rest_gap` · *Geltung:* Zuerst bewegt sich das langsame Gewicht um ein Achtel, danach das schnelle um ein Sechzehntel. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Pausen ohne äußere Wiederholung isolieren.

**KM-1149 · LAW · Erhaltener gewichteter Wert**

> Das Sechzehnfache des schnellen plus das Siebenfache des langsamen Gewichts bleibt erhalten.

*Lean:* `Research.Perception.MemoryConsolidationDynamics.conserved` · *Geltung:* Zwei reelle Register während eines reinen Ruheupdates. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die konstante Größe ist vom wirksamen Gewicht zu unterscheiden.

**KM-1150 · LAW · Wiederholte Konsolidierung**

> Nach n Ruheupdates gilt der Faktor 105/128 hoch n für den Abstand.

*Lean:* `Research.Perception.MemoryConsolidationDynamics.repeated_gap` · *Geltung:* Keine weiteren Lernereignisse zwischen den Schritten. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-1148 · *Status:* bewiesen

*NERVA:* Die Länge der Ruhephase explizit dokumentieren.

**KM-1151 · LAW · Schwächung in Ruhe**

> Das wirksame Gewicht sinkt genau bei einem vorher stärkeren schnellen Register.

*Lean:* `Research.Perception.MemoryConsolidationDynamics.efficacy_decreases_iff` · *Geltung:* Mischung der Register im Verhältnis drei zu eins. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein kleinerer Abstand garantiert keinen stärkeren Abruf.

**KM-1152 · NEC · Antrieb zur Reaktivierung**

> Für das Erreichen der Schwelle muss der Antrieb den Abfall an der Schwelle strikt übertreffen.

*Lean:* `Research.Perception.SpontaneousReactivation.reactivation_requires_drive` · *Geltung:* Unterschwelliger Beginn und affine obere Schranke mit positiver Steigung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine ruhende Spur allein begründet keine spontane Aktivierung.

**KM-1153 · LAW · Grenze spontaner Aktivierung**

> Bei exakter affiner Dynamik genügt der strikt über dem Schwellenabfall liegende Antrieb auch für einen endlichen Übertritt.

*Lean:* `Research.Perception.SpontaneousReactivation.eventual_crossing` · *Geltung:* Positiver Faktor kleiner eins, konstanter Antrieb und unterschwelliger Beginn. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-1152 · *Status:* bewiesen

*NERVA:* Den Grenzfall asymptotischer Annäherung separat behandeln.

**KM-1154 · IMP · Gleiche Reizpräferenz**

> Zwei positive Skalierungen derselben Antwort können keine entgegengesetzten Präferenzen erzeugen.

*Lean:* `Research.Perception.FunctionalSpecialization.uniform_impossible` · *Geltung:* Ein konstanter Multiplikator je Gruppe für beide Reize. · *Annahmen:* — · *Ziele:* G13 Selektive Aufmerksamkeit, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Wirkung der lokalen Vorgeschichte getrennt untersuchen.

**KM-1155 · LAW · Robuste gegenläufige Präferenz**

> Zwei gegensätzliche Präferenzen bleiben genau bei beiden Abständen über der doppelten Störgrenze strikt.

*Lean:* `Research.Perception.FunctionalSpecialization.tolerance_iff` · *Geltung:* Vier unabhängig störbare reelle Antworten mit derselben nichtnegativen Fehlerschranke. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Selektivität über Darstellungen anhand der kleinsten Reserve prüfen.

**KM-1156 · NEC · Zeitlich möglicher Einfluss**

> Unterschiedliche Zustände erfordern eine in der verstrichenen Schrittzahl erreichbare Anfangsdifferenz.

*Lean:* `Research.Perception.DevelopmentalIntegration.influence_needs_route` · *Geltung:* Gleiche lokale Dynamik und nur entlang von Kanten oder Zellspeichern übertragene Unterschiede. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Rückwirkung neuer Zellen nur bei vollständiger Erfassung der Kopplungen beurteilen.

**KM-1157 · NEC · Untere Schranke der Wirkzeit**

> Eine erreichbare Zelle hat höchstens die verstrichene Schrittzahl als Tiefe.

*Lean:* `Research.Perception.DevelopmentalIntegration.no_shortcut` · *Geltung:* Anfangstiefe null und Tiefenzuwachs höchstens eins pro Kante. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Geometrische Entfernung allein liefert keine solche Schranke.

**KM-1158 · IMP · Wirkungsloser Rückweg**

> Selbst eine direkte Kante kann bei gleicher Folgedynamik jede Ausgangsdifferenz verlieren.

*Lean:* `Research.Perception.DevelopmentalIntegration.route_without_effect` · *Geltung:* Zwei Zellen mit konstantem Folgezustand. · *Annahmen:* — · *Ziele:* G12 Kausaler Wissenserwerb, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den Eingriff neben dem Vorhandensein der Kanten messen.

**KM-1159 · LAW · Kontextwechsel mit zwei Reizen**

> Eine doppelte Auswahl gelingt genau bei einer Ausgangsdifferenz strikt zwischen den beiden Kontextdifferenzen.

*Lean:* `Research.Perception.SensorimotorPrediction.discriminates_iff` · *Geltung:* Zwei additive Bewertungen je Kontext. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G13 Selektive Aufmerksamkeit · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beide Richtungen des Wechsels am selben Bild prüfen.

**KM-1160 · IMP · Gleicher Kontextzuschlag**

> Eine gleiche additive Verschiebung beider Beiträge kann keine doppelte Auswahl bewirken.

*Lean:* `Research.Perception.SensorimotorPrediction.common_context_impossible` · *Geltung:* Unveränderte Grundantworten und strikte Entscheidungen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G13 Selektive Aufmerksamkeit · *Hängt ab von:* KM-1159 · *Status:* bewiesen

*NERVA:* Hohe Aktivität unter einem Zusatzreiz genügt nicht.

**KM-1161 · IMP · Ununterscheidbare Ersetzung**

> Bei überlappenden Beobachtungen können korrektes Belassen und sicheres Löschen einer Ersetzung nicht beide garantiert werden.

*Lean:* `Research.Perception.SensorimotorPrediction.ambiguous_correction` · *Geltung:* Deterministische Entscheidung allein aus der Beobachtung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G18 Selbstständige Fehlerkorrektur · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Auslassungen und Ersetzungen separat stören.

**KM-1162 · LAW · Untergrenze gemeinsamen Abrufs**

> Die Summe zweier Erfolgszahlen übersteigt die Populationsgröße höchstens um die Zahl gemeinsamer Erfolge.

*Lean:* `Research.Perception.ContinualGeneralization.retained_sharp` · *Geltung:* Zwei Teilmengen derselben endlichen Bevölkerung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Frühen und späten Abruf mit identischen Identitäten abgleichen.

**KM-1163 · IMP · Vollständiger Verlust bei konstanter Zahl**

> Gleiche Erfolgszahlen von je drei sind mit leerem Durchschnitt vereinbar.

*Lean:* `Research.Perception.ContinualGeneralization.unchanged_count_complete_loss` · *Geltung:* Verschiedene erfolgreiche Dreiermengen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gepaartes Behalten für A auch nach C angeben.

**KM-1164 · SUF · Transfer auf neue Handlungsfolgen**

> Übereinstimmende Übergänge auf einer abgeschlossenen Zustandsmenge übertragen sich auf jede endliche Folge.

*Lean:* `Research.Perception.ContinualGeneralization.word_transfer` · *Geltung:* Identischer Start innerhalb der Menge und deterministische Übergänge. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Ausgangszustände nach Teilhandlungen in die Prüfung aufnehmen.

**KM-1165 · IMP · Grenze isolierter Einzelschritte**

> Zwei vom Anfang aus korrekt beantwortete Einzelhandlungen können als Zweierfolge scheitern.

*Lean:* `Research.Perception.ContinualGeneralization.isolated_skills_do_not_compose` · *Geltung:* Deterministische Übergänge auf natürlichen Zahlen. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erfolg an einzelnen Zeichen begründet keine freie Kombination.

**KM-1166 · LAW · Stromteilung mit komplementären Toren**

> Ein beliebig tiefer Baum komplementärer Verzweigungen erhält die Summe vor der Gewichtung.

*Lean:* `Research.Perception.ReceptiveFieldDevelopment.split_conserves` · *Geltung:* Exakte reelle Arithmetik und Weiterleitung beider Zweige. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Initiale Strommenge und Verteilung auf Empfänger getrennt kontrollieren.

**KM-1167 · LAW · Grenze wiederholter Verschaltung**

> Die Ströme zweier korrespondierender Kontaktgruppen sind für alle Anregungen genau bei gleichen effektiven Gewichten gleich.

*Lean:* `Research.Perception.ReceptiveFieldDevelopment.aligned_iff` · *Geltung:* Endliche Menge ausgerichteter Zweige und frei wählbare reelle Anregung je Zweig. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Getrenntes Lernen an zwei Orten kann eine anfängliche Symmetrie brechen.

**KM-1168 · SUF · Abweichung nach lokalem Lernen**

> Die Stromdifferenz ist höchstens die einheitliche Gewichtsdifferenzschranke mal Gesamtanregung.

*Lean:* `Research.Perception.ReceptiveFieldDevelopment.drift_bound` · *Geltung:* Gleiche nichtnegative Anregung je korrespondierendem Zweig an beiden Orten. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vor der Schwellenbildung den Verlust der anfänglichen Symmetrie messen.

**KM-1793 · LAW · Zell- und Kontaktbilanz der Spiegelanordnung**

> Bei P Plätzen je Bank und K Zellen im gemeinsamen Hemmfeld sind genau 3P+K Zellen und 9P gerichtete Kontaktinzidenzen definiert.

*Lean:* `Research.Perception.RelaySymmetry.resources` · *Geltung:* Zwei afferente Kontakte, einer ins Hemmfeld und sechs Rück- und Hemmwege je Platz. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Rechnung erfasst angelegte Kontakte, einschließlich möglicher Parallelkontakte.

**KM-1794 · LAW · Paarweise gleiche Leitungsstrecken**

> Alle gespiegelten Kontakte haben dieselbe euklidische Länge wie ihre Partner.

*Lean:* `Research.Perception.RelaySymmetry.mirror_distance` · *Geltung:* Spiegelsymmetrische Einbettung beider Bänke und zugeordnete Kanten. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Für gleichartige Verzögerungen und Dämpfungen muss auch deren Längengesetz übereinstimmen.

**KM-1795 · SUF · Austausch der vollständigen Verläufe**

> Der Wechsel der Eingangsbank vertauscht beide Bankzustände in jedem Schritt und belässt die gemeinsamen Zellen unverändert.

*Lean:* `Research.Perception.RelaySymmetry.mirror_trajectory` · *Geltung:* Passende Starts, spiegelgleiche lokale Übergänge und Beiträge, kommutative Addition. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Gleichheit ist an der Ereignisfolge zu kontrollieren. Gleitkommaaddition kann die Voraussetzung verletzen.

**KM-1796 · LAW · Beobachtung der gewechselten Bank**

> Jede identische Auswertung derselben Bankhistorie liefert im gespiegelten Arm den Wert der jeweils anderen Bank.

*Lean:* `Research.Perception.RelaySymmetry.observation_exchange` · *Geltung:* Vollständige Spiegelsymmetrie der Zustandsverläufe. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1795 · *Status:* bewiesen

*NERVA:* Zeitliche Auswertung an derselben benannten Bank vergleicht direkte und mittelbare Ansteuerung.

**KM-1797 · SUF · Spiegelung gesperrter Kontakte**

> Bei gespiegelten Unterbrechungen bleiben ursprünglich gleiche Beiträge paarweise gleich.

*Lean:* `Research.Perception.RelaySymmetry.mirrored_cut` · *Geltung:* Sperre setzt den Kontaktbeitrag des jeweiligen Schritts auf null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage behandelt keine nachträgliche Löschung bereits versendeter Signale.

**KM-1798 · IMP · Gleiche Sperrzahl ohne Spiegelpaarung**

> Bereits eine exakt gleiche Sperre eines gerichteten Kontaktplatzes in beiden Armen kann die Paarungsbedingung verletzen.

*Lean:* `Research.Perception.RelaySymmetry.equal_cuts_unpaired` · *Geltung:* Ein Platz und ein gerichteter reziproker Weg. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Anzahl und Identität der gesperrten Wege getrennt ausweisen.

**KM-1799 · LAW · Erhaltene Zahl aktiver Zustellungen**

> Gleiche Ausgangsgrade je Quelle erhalten für jede identische aktive Quellmenge die Zahl der erreichten Kontaktenden.

*Lean:* `Research.Perception.RelayTransfer.equal_dose` · *Geltung:* Einfache bipartite Verschaltung mit einer Zustellung je aktivem Kontakt. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Verteilung der Zustellungen über Ziele bleibt offen.

**KM-1800 · NEC · Grenze für gemeinsam erreichbare Ziele**

> Bei m aktiven Quellen mit Ausgangsgrad d erreichen höchstens min(Z,⌊md/t⌋) von Z Zielen mindestens t Kontakte.

*Lean:* `Research.Perception.RelayTransfer.transfer_ceiling` · *Geltung:* Positive Kontaktschwelle und eine ungestörte Zustellung je Kontakt. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Restladung, ungleich starke und verzögerte Beiträge müssen separat kontrolliert werden.

**KM-1801 · IMP · Gleiche Zellzahl und gleiche Grade ohne Übertragungsgarantie**

> Zwei aktive Quellpaare erreichen jeweils eigene Zielzellen oder bleiben beide stumm, obwohl alle Ein- und Ausgangsgrade gleich sind.

*Lean:* `Research.Perception.RelayTransfer.contact_counterexample` · *Geltung:* Zwei disjunkte Vierergruppen, acht gleichwertige Kontakte, Schwelle zwei im selben Takt. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1799 · *Status:* bewiesen

*NERVA:* Die relative Anordnung der Impulse zu den Kontakten kann trennend wirken.

**KM-1802 · IMP · Rekrutierung ohne Unterscheidung**

> Eine geringere Schwelle aktiviert auf beide Eingaben alle Zielzellen der verteilten Projektion.

*Lean:* `Research.Perception.RelayTransfer.recruitment_collision` · *Geltung:* Vier Zielzellen mit je einer aktiven Quelle pro Reiz. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1801 · *Status:* bewiesen

*NERVA:* Mehr Empfängeraktivität genügt nicht für bessere Reiztrennung.

**KM-1803 · IMP · Verlust der Quellidentität**

> Gleiche Zählvektoren der beiden Eingaben bleiben bei jeder weiteren ausschließlich darauf aufbauenden Auswertung identisch.

*Lean:* `Research.Perception.RelayTransfer.count_collision` · *Geltung:* Fester nachfolgender Zustand und keine weiteren Eingänge. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein zusätzlicher Zeit- oder Quellenkanal ändert die Modellannahme.

**KM-1804 · LAW · Störfeste selektive Übertragung**

> Bei Störradius r genügt und erfordert die exklusive Weiterleitung eine Schwelle oberhalb von b+r und höchstens bei a−r.

*Lean:* `Research.Perception.RelayTransfer.robust_cut` · *Geltung:* Unabhängig beschränkte additive Fehler an Nutz- und Vergleichseingang. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Gleichheit an der oberen Grenze ist zulässig.

**KM-1805 · LAW · Gemeinsame Schwelle für zwei Kontexte**

> Eine robuste gemeinsame Auslöseschwelle existiert genau dann, wenn der kleinere gewünschte Wert den größeren Gegenwert um mehr als zwei Fehlerradien übersteigt.

*Lean:* `Research.Perception.RelayTransfer.shared_margin` · *Geltung:* Zwei Kontexte mit vertauschten gewünschten Antworten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1804 · *Status:* bewiesen

*NERVA:* Die Randwerte lassen sich mit einer festen Auswertungsmethode prüfen.

**KM-1806 · IMP · Rangwechsel ohne gemeinsame Schwelle**

> In jedem der beiden Kontexte reicht der Abstand für eine eigene robuste Schwelle. Selbst dann kann die gemeinsame Schwelle fehlen.

*Lean:* `Research.Perception.RelayTransfer.ranking_insufficient` · *Geltung:* Wertepaare drei und zwei sowie zwei und eins, Fehlerradius ein Viertel. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1805 · *Status:* bewiesen

*NERVA:* Ein Wechsel des Gewinners ist schwächer als exklusive Weiterleitung an einer festen Schwelle.

**KM-1807 · IMP · Gleicher Zusatzstrom**

> Der schwächere Eingang kann bei gleichem Versatz beider Ströme keine gemeinsame Schwelle exklusiv erreichen.

*Lean:* `Research.Perception.RelayTransfer.common_drive_blocked` · *Geltung:* Störfester Vergleich bei gleichem Ausgangszustand. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine ungerichtete Rekrutierung erklärt keine kontextabhängige Auswahl.

**KM-1808 · LAW · Lokale Schwellenänderung durch einen Spike**

> Bei sonst gleichem Verlauf beträgt die zusätzliche Schwellenlast α mal exp(−Δ/8).

*Lean:* `Research.Perception.RelayAdaptation.spike_gap` · *Geltung:* Ein Spike mit Anstieg α und anschließender Ruhezeit Δ in Millisekunden. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine lokale Schwellenverschiebung benötigt hier keine Änderung der Kontaktgewichte.

**KM-1809 · LAW · Abklingen eines lokalen Schwellenrests**

> Während ununterbrochener Stille verschwindet die Restschwelle im Grenzwert.

*Lean:* `Research.Perception.RelayAdaptation.fades` · *Geltung:* Endlicher Startüberschuss und exponentieller Zerfall mit Zeitkonstante acht Millisekunden. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kurzzeitige Anpassung kann ohne neue Spikes abklingen.

**KM-1810 · SUF · Beschränkte Schwelle bei Abstand**

> Bei Mindestabstand τ und a = exp(−τ/8) liegt die Zusatzschwelle vor jedem betrachteten Ereignis zwischen null und αa/(1−a).

*Lean:* `Research.Perception.RelayAdaptation.separated_events` · *Geltung:* Startwert null, τ positiv, Anstieg α nichtnegativ und höchstens ein Spike pro Schritt. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Schranke gilt zum Zeitpunkt vor dem Anstieg. Eine Anwendung auf Spikes erfordert ihren tatsächlichen Mindestabstand.

**KM-1811 · IMP · Fehlender Abstand**

> Ohne Zeitfortschritt erzeugen n angenommene Anstiege den Überschuss nα.

*Lean:* `Research.Perception.RelayAdaptation.no_gap` · *Geltung:* Mathematische Iteration ohne Refraktärbedingung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1810 · *Status:* bewiesen

*NERVA:* Das Beispiel erklärt die Voraussetzung eines Mindestabstands.

**KM-1812 · LAW · Verlust eines knappen Signals**

> Ein sonst aktives Signal verstummt genau im halboffenen Bereich zwischen Grundschwelle plus Hemmung und diesem Wert plus Anpassung.

*Lean:* `Research.Perception.RelayAdaptation.suppression_band` · *Geltung:* Ein skalarer Eingangsvergleich bei unverändertem Antrieb. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein sinkender Stilleanteil ist keine zwingende Wirkung der Adaptation.

**KM-1813 · LAW · Zeit bis zur erneuten Zulassung**

> Bei Überschuss a und positiver Antriebsreserve m ist die gehaltene Schwelle nach Ruhezeit Δ genau für Δ ≥ 8 log(a/m) erreichbar.

*Lean:* `Research.Perception.RelayAdaptation.release_time` · *Geltung:* Positive Werte und sonst unveränderte Spannung ohne Refraktärblock. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zeit ist in Millisekunden angegeben. Negative Grenzwerte erlauben sofortige Zulassung.

**KM-1814 · LAW · Selektivität durch örtlich unterschiedliche Anpassung**

> Für den schwächeren Eingang existiert eine robuste exklusive Schwelle genau dann, wenn die zusätzliche Anpassung des Rivalen die Antriebslücke plus zwei Fehlerradien übersteigt.

*Lean:* `Research.Perception.RelayAdaptation.weaker_preferred` · *Geltung:* Zwei skalare Antriebe mit getrenntem Schwellenüberschuss, gemeinsamer Grundschwelle und additiven Fehlern. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1804 · *Status:* bewiesen

*NERVA:* Die Existenz einer Schwelle garantiert keinen solchen Zustand im Gewebe.

**KM-1815 · IMP · Zeitliche Lage statt bloßer Spikezahl**

> Bei je einem Spike in zwei gleich langen Intervallen hinterlässt ein später Spike strikt mehr Zusatzschwelle als ein früher.

*Lean:* `Research.Perception.RelayAdaptation.early_late` · *Geltung:* Positiver Anstieg, positive Intervalldauer und gleicher Start bei null. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1808 · *Status:* bewiesen

*NERVA:* Die Zahl der Spikes legt den Rest der Anpassung am Prüfzeitpunkt nicht fest.

**KM-1816 · LAW · Gespiegelte horizontale Pools**

> Die drei XOR-Zuordnungen sind selbstinvers und verschieben die Spalte um null, zwei oder vier Stellen. Die Restklasse innerhalb der Zweiergruppe bleibt gleich.

*Lean:* `Research.Perception.LateralPools.column_laws` · *Geltung:* Acht horizontale Stellen und Zweiergruppen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der Partnerwechsel kann ohne neue Kontaktplätze untersucht werden.

**KM-1817 · LAW · Ein hemmender Kontakt je Empfänger**

> Jede Empfängeradresse hat genau einen eingehenden Kontakt aus den hemmenden Pools.

*Lean:* `Research.Perception.LateralPools.unique_source` · *Geltung:* Vollständige Adressierung von zwei Bänken, acht mal acht Stellen und sechs Kanälen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1816 · *Status:* bewiesen

*NERVA:* Eine geänderte Quellenidentität kann den Eingang auch bei unverändertem Grad verändern.

**KM-1818 · LAW · Acht Ausgänge je Pool**

> Jeder Pool erreicht in jeder der drei Zuordnungen genau acht verschiedene Empfänger.

*Lean:* `Research.Perception.LateralPools.fixed_fan` · *Geltung:* Vier betroffene Adressen pro Pool in jeder der zwei Zielbänke. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1816 · *Status:* bewiesen

*NERVA:* Beim Partnerwechsel bleibt die Empfängerzahl je Pool erhalten.

**KM-1819 · LAW · Eigener oder benachbarter Pool**

> Nur bei der unveränderten Zuordnung fällt der Empfänger in dieselbe horizontale Zweiergruppe wie der Senderpool.

*Lean:* `Research.Perception.LateralPools.same_tile_iff` · *Geltung:* Zwei mal zwei Stellen pro Pool, gleichbleibende vertikale Position. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1816 · *Status:* bewiesen

*NERVA:* Die Nachbarbedingung unterdrückt andere Stellen als der eigene Pool.

**KM-1820 · LAW · Ressourcen des Poolvergleichs**

> 96 Pools und 768 hemmende Kontaktplätze sind Teil von 1248 Zellen und 3456 gerichteten Kontaktplätzen.

*Lean:* `Research.Perception.LateralPools.fixed_resources` · *Geltung:* Vollständige Belegung des Schaltplans aus LR-0089 mit sechs Kanälen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Rechnung gibt keine Laufzeit und keine Spikezahl vor.

**KM-1821 · LAW · Erhaltene Summe bei Umordnung**

> Die Summe einer festen Liste von Kontaktbeiträgen bleibt bei der Zuordnung zu den Empfängern erhalten.

*Lean:* `Research.Perception.LateralPools.permutation_total` · *Geltung:* Kommutative Summation und unveränderte Beiträge. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1817 · *Status:* bewiesen

*NERVA:* Neue Freisetzungen infolge der Rückkopplung sind gesondert zu prüfen.

**KM-1822 · LAW · Grenze der Dämpfungskompensation**

> Ein gewünschter Betrag w bei positiver Dämpfung a ist mit nominaler Obergrenze C genau für w ≤ aC realisierbar.

*Lean:* `Research.Perception.LateralPools.under_cap` · *Geltung:* Nominaler Betrag w/a in reeller Arithmetik. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei begrenzten Gewichten die tatsächlichen Beträge kontrollieren.

**KM-1823 · LAW · Grenzen eines einzelnen Hemmimpulses**

> Der Restbetrag liegt zwischen null und dem gesendeten Betrag.

*Lean:* `Research.Perception.LateralField.pulse_bounds` · *Geltung:* Nichtnegative Ladung, Restfaktor im Einheitsintervall, kein Rücksetzen vor der Probe. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die gemessene Gesamtspannung enthält weitere Beiträge.

**KM-1824 · LAW · Spätere rechtzeitige Ankunft**

> Die spätere zweier rechtzeitiger Ankünfte desselben positiven Impulses wirkt am Stichtag stärker.

*Lean:* `Research.Perception.LateralField.later_stronger` · *Geltung:* Endlicher diskreter Zeitabstand und positiver Restfaktor kleiner als eins. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Größere Verzögerung kann vor einer späten Probe mehr Hemmung hinterlassen.

**KM-1825 · LAW · Maximum am Stichtag**

> Ankunft genau zur Messung liefert mehr Restbetrag als eine frühere Ankunft. Ein weiterer Takt Verzögerung liefert null.

*Lean:* `Research.Perception.LateralField.time_peak` · *Geltung:* Positiver sichtbarer Impuls und Restfaktor strikt zwischen null und eins. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1824 · *Status:* bewiesen

*NERVA:* Die Verarbeitungsreihenfolge am Stichtag muss mit dem Messmodell übereinstimmen.

**KM-1826 · LAW · Geschachtelte Einzugsgebiete**

> Bei Erweiterung des Radius sinkt die Summe der lokalen Hemmung nicht.

*Lean:* `Research.Perception.LateralField.field_range` · *Geltung:* Unveränderte Liste von Impulsen, Verzögerungen und nichtnegativer Restfaktor. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Behauptung gilt für Hinzunahme und ist von Umverdrahtung zu unterscheiden.

**KM-1827 · LAW · Räumliche und zeitliche Erreichbarkeit**

> Positive Gesamthemmung ist gleichbedeutend mit mindestens einem positiven Beitrag innerhalb der Reichweite und vor oder am Stichtag.

*Lean:* `Research.Perception.LateralField.access_iff` · *Geltung:* Positiver Restfaktor bis eins und endliche Impulsliste. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die geometrische Nähe allein prüft keine rechtzeitige Zustellung.

**KM-1828 · IMP · Reichweite bei Ersatz eines Kontakts**

> Der Wechsel zu einem weiter entfernten Sender mit demselben Betrag kann die rechtzeitige Hemmung auf null reduzieren.

*Lean:* `Research.Perception.LateralField.rewire_counterexample` · *Geltung:* Ein alter und ein neuer Kontakt, der neue kommt einen Takt zu spät. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine Reichweitenerweiterung durch Austausch kann die Wirkung umkehren.

**KM-1829 · LAW · Zwei Reserven für exklusive Weiterleitung**

> Die Hemmung des gewünschten Empfängers darf dessen kleinste Reserve erreichen. Die Hemmung des Rivalen muss dessen größte Reserve strikt übertreffen.

*Lean:* `Research.Perception.LateralReserve.robust_iff` · *Geltung:* Unabhängige additive Störungen und gemeinsamer nichtnegativer Faktor. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gleichheit an der Rivalengrenze bedeutet ein verfehltes Ausschlusskriterium.

**KM-1830 · LAW · Existenz einer passenden Hemmstärke**

> Ist der Rivale vorab aktiv, braucht man nichtnegative Eigenreserve m, positive Rivalenlast y und entweder Eigenlast null oder xn kleiner als my für Eigenlast x und Rivalenreserve n.

*Lean:* `Research.Perception.LateralReserve.feasible` · *Geltung:* Nichtnegative Lasten und frei wählbare nichtnegative Stärke. Ein schon stiller Rivale erfordert nur m ≥ 0. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Existenz einer Lösung im Modell belegt keine Selbstregulation.

**KM-1831 · LAW · Sichere Stärke bei unsicheren Lasten**

> Auf dem Lastrechteck genügt und erfordert robuste Auswahl den Erfolg bei maximaler Eigen- und minimaler Rivalenlast.

*Lean:* `Research.Perception.LateralReserve.exact_at_extremes` · *Geltung:* Alle Kombinationen sind erlaubt und die Höchstlast ist nichtnegativ. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gekoppelte Lasten können die Eckkombination unerreichbar machen.

**KM-1832 · IMP · Ausfall unter der Grundschwelle**

> Negative Reserve des gewünschten Empfängers schließt robuste Weiterleitung durch reine Hemmung aus.

*Lean:* `Research.Perception.LateralReserve.weak_impossible` · *Geltung:* Fester Antrieb und nichtnegative Eigenlast. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage betrifft einen Vergleich ohne zusätzliche Rekrutierung.

**KM-1833 · NEC · Notwendiger Kontakt zum Rivalen**

> Zum Ausschluss eines zunächst aktiven Rivalen ist mindestens ein positiver rechtzeitiger Hemmimpuls in seiner Reichweite nötig.

*Lean:* `Research.Perception.LateralReserve.contact_needed` · *Geltung:* Feste Antriebe und positiver Restfaktor bis eins. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1827 · *Status:* bewiesen

*NERVA:* Erreichbarkeit ist eine Vorbedingung. Die tatsächliche Stärke bleibt zu prüfen.

**KM-1834 · IMP · Nur die mittlere Stärke genügt**

> Bei konstruierten Reserven lässt Faktor 0,4 den Rivalen zu, Faktor eins trennt und Faktor 1,8 verliert das schwache Signal.

*Lean:* `Research.Perception.LateralReserve.middle_only` · *Geltung:* Einzelne feste Lasten und Reserven aus dem Zahlenbeispiel. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Das Beispiel ist keine Vorhersage des besten Faktors.

**KM-1835 · IMP · Unverträgliche Einzelbereiche**

> Zwei einzeln lösbare Proben und ihr Lastmittel lassen keine gemeinsame Stärke für beide Proben zu.

*Lean:* `Research.Perception.LateralReserve.separate_windows` · *Geltung:* Zwei konkrete Lastpaare bei gleichen Reserven. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein günstiger Mittelwert kann den Verlust einzelner Reize verdecken.

**KM-1836 · LAW · Trenngewinn bei Rekrutierung und Ausfall**

> Der wirksame Jaccard-Abstand steigt genau dann, wenn die gewichteten Zugänge der Vereinigung und Abgänge des Schnitts die gegenläufigen Änderungen überwiegen.

*Lean:* `Research.Perception.LateralSeparation.turnover_iff` · *Geltung:* Beide Proben vor und nach dem Eingriff beidseitig aktiv, Kennungen vergleichbar. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Bilanz erlaubt auch zusätzliche Aktivierung in einem rückgekoppelten Netz.

**KM-1837 · LAW · Anschluss an reine Unterdrückung**

> Bei ausschließlichem Wegfall von Aktivität ergibt die Änderungsbilanz dieselbe Trennbedingung wie LR-0079.

*Lean:* `Research.Perception.LateralSeparation.thinning_agrees` · *Geltung:* Beidseitige Aktivität und Teilmengenrelation je Reiz. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1836 · *Status:* bewiesen

*NERVA:* Vor einer reinen Ausdünnungsrechnung die Zellmengen vergleichen.

**KM-1838 · IMP · Einseitige Stille zählt nicht als Trenngewinn**

> Bei Ausfall mindestens einer Reizantwort kann der wirksame Abstand nicht über seinen vorherigen Wert steigen.

*Lean:* `Research.Perception.LateralSeparation.no_gain_if_silent` · *Geltung:* Aktivitätsbedingung des wirksamen Jaccard-Abstands. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Für die Gegenprobe die fehlende Antwort ausdrücklich erfassen.

**KM-1839 · IMP · Höherer Abstand durch zusätzliche Zellen**

> Der Abstand kann bei gleichbleibender gemeinsamer Aktivität allein durch neu rekrutierte Antworten steigen.

*Lean:* `Research.Perception.LateralSeparation.gain_by_recruitment` · *Geltung:* Drei mögliche Zellkennungen und zwei aktive Reizantworten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1836 · *Status:* bewiesen

*NERVA:* Ein Trenngewinn beweist keine selektive Unterdrückung.

**KM-1840 · IMP · Trenngewinn trotz Verlust aller alten exklusiven Antworten einer Seite**

> Der Trennwert kann auf eins steigen, obwohl die einzige ursprünglich exklusive Zelle der ersten Seite verstummt.

*Lean:* `Research.Perception.LateralSeparation.gain_despite_loss` · *Geltung:* Reine Ausdünnung bei erhaltenen beidseitigen Antworten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1836 · *Status:* bewiesen

*NERVA:* Kennungen der schwachen Antworten über die Änderungen hinweg verfolgen.

**KM-1841 · IMP · Perfekte Trennung bei vertauschter Zuordnung**

> Zwei Proben mit maximalem Trennwert können sämtliche Antwortkennungen der beiden Reize vertauschen.

*Lean:* `Research.Perception.LateralSeparation.swapped_codes` · *Geltung:* Zwei disjunkte Zellmengen und eine spätere Vergleichsprobe. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zuordnung zur ursprünglichen Referenz zusätzlich prüfen.

**KM-1842 · LAW · Gleicher Kosinus bei schwächerem Signal**

> Ein gemeinsamer positiver Faktor der Probe lässt den Kosinus gegen eine feste Referenz unverändert.

*Lean:* `Research.Perception.LateralRecall.unchanged` · *Geltung:* Normierung in einem reellen Skalarproduktraum. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Rangfolge und absolute Signalreserve getrennt messen.

**KM-1843 · LAW · Rang und normierter Abstand**

> Die bevorzugte Referenz nach Kosinus ist genau die näher liegende unter den normierten Vektoren.

*Lean:* `Research.Perception.LateralRecall.nearest_iff` · *Geltung:* Beide Referenzen haben positive Norm. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Aussage bezieht sich auf die normierte Darstellung.

**KM-1844 · IMP · Kollision normierter Referenzen**

> Zwei gleiche normierte Referenzen schließen eine strikte richtige Wahl für die betreffende Klasse aus.

*Lean:* `Research.Perception.LateralRecall.tied_reference` · *Geltung:* Mindestens ein konkurrenter Eintrag mit derselben Richtung. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei gleicher Richtung helfen stärkere Testsignale allein nicht.

**KM-1845 · LAW · Scharfe Störgrenze über alle Rivalen**

> Die gerichtete Projektion der Probe auf jede Differenz aus eigener und fremder normierter Referenz muss den Fehlerradius mal Differenznorm strikt übersteigen.

*Lean:* `Research.Perception.LateralRecall.full_margin` · *Geltung:* Geschlossene additive Fehlerkugel vor Normierung, nichtleere Eigenreferenz und mindestens ein Rivale. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei diskreten Spikefolgen ist die Bedingung hinreichend. Der ungünstigste reelle Fehler muss dort nicht erreichbar sein.

**KM-1846 · IMP · Stille in der Fehlerkugel**

> Ein Fehlerradius ab der Norm des Testsignals schließt robuste Wiedererkennung aus.

*Lean:* `Research.Perception.LateralRecall.no_reserve` · *Geltung:* Jede reelle Störung innerhalb der Kugel ist zulässig und Stille zählt als Fehler. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine sehr kleine Antwort kann bereits durch eine kleine absolute Störung ausfallen.

**KM-1847 · LAW · Skalierung der absoluten Störreserve**

> Multiplikation von Testsignal und Fehlerradius mit demselben positiven Faktor lässt den robusten Erfolg unverändert.

*Lean:* `Research.Perception.LateralRecall.scaled_reserve` · *Geltung:* Fester Referenzsatz mit mindestens einem Rivalen. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1845 · *Status:* bewiesen

*NERVA:* Unveränderte Rangfolge kann mit proportional kleinerer absoluter Störreserve einhergehen.

**KM-1848 · SUF · Störung der Probe und der Referenzen**

> Die Rangfolge bleibt erhalten, wenn die Summe der Schranken für Proben- und Referenzverschiebung unter der alten gerichteten Projektion bleibt.

*Lean:* `Research.Perception.LateralRecall.moving_references` · *Geltung:* Normen der Änderung der Probe und der Änderung der normierten Referenzdifferenz sind bekannt. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Den Referenzwechsel bei Adaptation zusätzlich zur Änderung der aktuellen Antwort messen.

**KM-1849 · LAW · Schritt der proportionalen Anpassung**

> Innerhalb eines gültigen Intervalls ändert sich die gekappte Schwelle um höchstens die Lernrate mal dem Betrag der lokalen Ratenabweichung.

*Lean:* `Research.Perception.RateControl.step_bound` · *Geltung:* Nichtnegative Lernrate und gleiche Einheit von Beobachtung und Sollwert. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bei unbeschränkten Raten ist zusätzlich eine Begrenzung je Schritt sinnvoll.

**KM-1850 · LAW · Fixpunkte der proportionalen Regel**

> Ein Fixpunkt trifft die Zielrate oder liegt an einer Grenze, über die der angeforderte Schritt hinausgeht.

*Lean:* `Research.Perception.RateControl.fixed_iff` · *Geltung:* Positive Lernrate und gültiger Startwert, ohne zusätzliche Eingangssperre. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine konstante Schwelle kann eine unerreichte Zielrate verdecken.

**KM-1851 · LAW · Schwelle unter Stille**

> Bei n Beobachtungen mit Rate null fällt die Schwelle um n mal Lernrate mal Zielrate bis zur unteren Grenze.

*Lean:* `Research.Perception.RateControl.silent_run` · *Geltung:* Nichtnegative Ziel- und Lernrate, keine zusätzliche Eingangssperre. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine stumme Ausgabe kann noch mit einer positiven Ratenspur einhergehen.

**KM-1852 · IMP · Dauerhafte Überschreitung der Zielrate**

> Bei gleichbleibend zu hoher Aktivität kann die Schwelle dauerhaft am oberen Rand verbleiben.

*Lean:* `Research.Perception.RateControl.saturated` · *Geltung:* Ein zulässiger gemessener Verlauf ohne vorgegebene Rückwirkung der Schwelle auf die Rate. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1850 · *Status:* bewiesen

*NERVA:* Die Schwellenkappung garantiert keine Erholung von Überaktivität.

**KM-1853 · LAW · Bilanz der Ratenfehler**

> Die Lernrate mal der Summe der lokalen Ratenfehler ist gleich der Differenz zwischen End- und Startschwelle.

*Lean:* `Research.Perception.RateControl.balance` · *Geltung:* Im ganzen Beobachtungsabschnitt greifen weder Kappung noch zusätzliche Sperre. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein mittlerer Fehler nahe null kann zwischenzeitliche starke Abweichungen verdecken.

**KM-1854 · LAW · Beiträge zur exponentiellen Ratenspur**

> Die mit dem Verlustfaktor gewichtete Summe der Endmessungen entspricht den neuen Beiträgen plus der übertragenen Differenz von Anfangs- und Endspur.

*Lean:* `Research.Perception.RateControl.estimator_balance` · *Geltung:* Gleich lange Fenster und konstanter Übertrag, Zeitpunkte innerhalb jedes Fensters in den Beiträgen erfasst. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die rohe Spikezahl und die gemittelte Schätzung getrennt ausweisen.

**KM-1855 · SUF · Erreichbarkeitsgrenze bei seltenen Impulsen**

> Unterschreiten neue Beiträge samt übertragener Startspur den geforderten Ersatz des Zerfalls, liegt die mittlere Endmessung unter dem Ziel.

*Lean:* `Research.Perception.RateControl.rare_shortfall` · *Geltung:* Übertrag zwischen null und eins ohne eins, nichtnegative Endspur und Vergleich über den gegebenen Horizont. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1854 · *Status:* bewiesen

*NERVA:* Für seltene Reize kann das Erreichen einer Zielrate zusätzliche Antworten auf andere Ereignisse erfordern.

**KM-1856 · SUF · Zu wenig Aktivität in zwanzig Fenstern**

> Bei höchstens 70 Hz summierten Neubeiträgen liegt der Mittelwert der zwanzig Endmessungen unter 18 Hz.

*Lean:* `Research.Perception.RateControl.sparse_example` · *Geltung:* Anfangsspur null, nichtnegative Endspur, 25 ms Fenster und 100 ms exponentieller Zerfall. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1855 · *Status:* bewiesen

*NERVA:* Die Zahl der Eingangsbilder allein liefert diese Beitragsschranke nicht.

**KM-1857 · LAW · Lokale Fehlerfortpflanzung**

> Der neue Schwellenabstand ist höchstens der alte Abstand mal q zuzüglich Lernrate mal Beobachtungsfehlergrenze.

*Lean:* `Research.Perception.RateStability.contraction` · *Geltung:* Erreichbarer Referenzpunkt, negative Rückkopplung mit Steigungsbetrag zwischen m und M und positiver Lernrate η mit ηM kleiner zwei. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die obere Grenze q ist das Maximum aus 1−ηm und ηM−1.

**KM-1858 · SUF · Invarianter Fehlerbereich**

> Ein Anfangsabstand bis ηε geteilt durch 1−q bleibt bei Fehlern bis ε in diesem Bereich.

*Lean:* `Research.Perception.RateStability.tolerance` · *Geltung:* Kontraktionsfaktor q kleiner eins für das lokale Antwortmodell in jedem Fenster. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1857 · *Status:* bewiesen

*NERVA:* Eine schwankende Ratenschätzung muss die Fehlerannahme tatsächlich erfüllen.

**KM-1859 · SUF · Konvergenz der Schwelle**

> Die proportionale Regel führt die Schwelle zum vorgegebenen Arbeitspunkt.

*Lean:* `Research.Perception.RateStability.threshold_limit` · *Geltung:* Arbeitspunkt im zulässigen Bereich, Steigungsbetrag in einem positiven begrenzten Intervall, ηM kleiner zwei und keine Zusatzfehler. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1857 · *Status:* bewiesen

*NERVA:* Die Reaktion des restlichen Gewebes ist eine Voraussetzung der Rechnung.

**KM-1860 · SUF · Konvergenz der beobachteten Rate**

> Unter derselben negativen Rückkopplung nähert sich die beobachtete Rate dem lokalen Zielwert.

*Lean:* `Research.Perception.RateStability.activity_limit` · *Geltung:* Über den ganzen Verlauf begrenzte Steigung relativ zum erreichbaren Arbeitspunkt und keine Zusatzfehler. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1859 · *Status:* bewiesen

*NERVA:* Die Bedingung lässt sich aus einem beschränkten Schwellenverlauf allein nicht ableiten.

**KM-1861 · IMP · Periodischer Grenzfall**

> Bei ηM gleich zwei und Antwortfunktion eins minus Schwelle wechseln zwei gültige Randwerte einander ab.

*Lean:* `Research.Perception.RateStability.critical_cycle` · *Geltung:* Zielwert ein Halb, Schwellenintervall ein Viertel bis drei Viertel und Lernrate zwei. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schon eine exakt fallende Antwortkurve kann bei zu großer Lernrate eine Schwingung erzeugen.

**KM-1862 · LAW · Erlaubter Bereich der langsamen Schwelle**

> Eine Wartung setzt die langsame Schwelle auf einen Wert zwischen 0,55 und 1,50.

*Lean:* `Research.Perception.RateAccess.threshold_range` · *Geltung:* Doppelt gekappte lokale Regel in exakter reeller Arithmetik. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der schnelle spikeabhängige Überschuss wird gesondert addiert.

**KM-1863 · LAW · Höchstens 0,035 pro Wartung**

> Der Betrag der Änderung der langsamen Schwelle ist höchstens 0,035.

*Lean:* `Research.Perception.RateAccess.bounded_change` · *Geltung:* Gültige Ausgangsschwelle, beliebige lokale Schätzwerte. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Begrenzung setzt eine Mindestzahl von Schritten für größere Verschiebungen.

**KM-1864 · LAW · Genaue Absenkbedingung**

> Die Schwelle fällt genau für Rate unter 18 Hz, absolute Eingangsstärke mindestens vier pro Sekunde und Schwelle über 0,55.

*Lean:* `Research.Perception.RateAccess.drop_iff` · *Geltung:* Gültige Schwelle und positive Lernrate. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Messung muss sowohl den Schwellenrand als auch die Eingangssperre erfassen.

**KM-1865 · LAW · Erhöhung auch bei schwachem Eingang**

> Die Schwelle steigt genau für Rate über 18 Hz und Schwelle unter 1,50.

*Lean:* `Research.Perception.RateAccess.rise_iff` · *Geltung:* Gültige Schwelle und positive Lernrate. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Eingangssperre betrifft ausschließlich negative Änderungen.

**KM-1866 · SUF · Anschluss an das proportionale Vergleichsmodell**

> Schwelle und beobachtete Rate konvergieren zum Arbeitspunkt und zu 18 Hz, wenn der lineare Schritt stets zugelassen wird und die Rückkopplung die Kontraktionsannahmen erfüllt.

*Lean:* `Research.Perception.RateAccess.conditional_limits` · *Geltung:* Jeder angeforderte Schritt höchstens 0,035 im Betrag, jede notwendige Senkung zugelassen und gültige Steigungsgrenzen. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1859, KM-1860 · *Status:* bewiesen

*NERVA:* Kappung und Sperre können den Nachweis im Versuch außer Kraft setzen.

**KM-1867 · LAW · Zeitfenster für eine Absenkung nach Ruhe**

> Bei zwei abklingenden Spuren muss die Ausgangsrate unter der rückgerechneten oberen Grenze und die absolute Eingangsgröße mindestens auf ihrer rückgerechneten unteren Grenze liegen.

*Lean:* `Research.Perception.RateAccess.rest_gate` · *Geltung:* Schwelle über 0,55, positiver Lernfaktor, 100 ms Ratenzerfall und separat angegebene Eingangszeitkonstante ohne neue Beiträge. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1864 · *Status:* bewiesen

*NERVA:* Längere Ruhe kann auch die Eingangsfreigabe beenden.

**KM-1868 · LAW · Zahl der tatsächlich freigegebenen Schritte**

> Bei durchgehend gemessener Nullrate fällt die Schwelle bis zum Boden um die Anzahl der freigegebenen Wartungen mal das Minimum aus 0,035 und 18η.

*Lean:* `Research.Perception.RateAccess.quiet_run` · *Geltung:* Nichtnegative Lernrate und gültige Startschwelle. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zahl der Wartungen mit ausreichender Versorgung ist gesondert zu zählen.

**KM-1869 · LAW · Erste Antwort nach einer Folge ohne Aktivität**

> Die Anregung abzüglich schneller Schwellenlast und Hemmung muss die Untergrenze und den um die verfügbaren Schritte gesenkten Ausgangswert erreichen.

*Lean:* `Research.Perception.RateAccess.reopens_iff` · *Geltung:* Fester skalarer Eingangsvergleich nach einer Folge gemessener Nullraten. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1868 · *Status:* bewiesen

*NERVA:* Ein veränderter schneller Überschuss kann den Zugang trotz niedriger Grundschwelle sperren.

**KM-1870 · IMP · Gleiche Freigabe bei gegensätzlicher Wirkung**

> Rein hemmende und rein erregende Eingänge können dieselbe Absenkung zulassen und beim Vergleich entgegengesetzte Antworten auslösen.

*Lean:* `Research.Perception.RateAccess.unsigned_input` · *Geltung:* Beide Beispiele verwenden denselben Absolutbetrag und dieselbe anfängliche Nullrate. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die absolute Eingangsgröße belegt keine wirksame Nettoanregung.

**KM-1871 · SUF · Kein Ausschlag allein durch die abgesenkte Schwelle**

> Nach der Wartung reicht Anregung null für den Auslösevergleich nicht aus.

*Lean:* `Research.Perception.RateAccess.no_rest_spike` · *Geltung:* Nichtnegative schnelle Zusatzschwelle und Hemmung ohne andere Antriebe. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1862 · *Status:* bewiesen

*NERVA:* Restspannung und rekurrente Anregung sind gesonderte mögliche Ursachen einer Entladung.

**KM-1872 · IMP · Zu niedrige Schwellenuntergrenze**

> Eine zulässige Absenkung bis null kann bei Anregung null den nichtstrikten Vergleich auslösen.

*Lean:* `Research.Perception.RateAccess.induced_rest_response` · *Geltung:* Vergleich wird ausgewertet, ohne schnelle Schwellenlast und ohne Hemmung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine leere Ereigniswarteschlange löst nicht zwangsläufig eine Auswertung aus.

**KM-1873 · IMP · Gleiche Verteilung bei anderer Zellzuordnung**

> Der Austausch zweier Schwellen zwischen Zellen kann die einzige aktive Antwort entfernen.

*Lean:* `Research.Perception.RateAccess.reassignment` · *Geltung:* Feste Antriebe und dieselben beiden Schwellenwerte vor und nach der Umordnung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die lokale Zuordnung erworbener Schwellen braucht einen eigenen Vergleich.

**KM-1874 · LAW · Langsame und schnelle Schwellen unter Hemmung**

> Ein gewünschter Antrieb muss beide Schwellenanteile, Hemmung und Fehlerradius decken. Der Rivale muss selbst nach positiver Störung strikt unter seiner Gesamtgrenze bleiben.

*Lean:* `Research.Perception.RateAccess.selective_iff` · *Geltung:* Getrennte lokale Lasten und beschränkte additive Störungen beim festen Vergleich. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein Gewinn bei der Rekrutierung kann gleichzeitig den Rivalen zulassen.

**KM-1875 · LAW · Gemeinsame Trennschwelle**

> Ein gemeinsamer Schwellenwert trennt zwei Präsentationen genau oberhalb des stärksten Rivalen und höchstens auf der schwächsten gewünschten Antwort.

*Lean:* `Research.Perception.EnsembleCompetition.threshold_interval` · *Geltung:* Zwei konkurrierende Empfänger je Präsentation mit Auslösung bei Potential gleich der Schwelle. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein einheitlicher Schwellenvergleich braucht über beide Präsentationen hinweg eine gemeinsame Trennlücke.

**KM-1876 · NEC · Aktive Zielantwort bei Trennung**

> Bleibt das Potential des gewünschten Empfängers unter der Schwelle, kann seine Antwort beim festen Vergleich keine selektive Zuordnung sein.

*Lean:* `Research.Perception.EnsembleCompetition.silence_rejected` · *Geltung:* Skalarer Potentialvergleich je Empfänger. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Eine vollständig stumme Antwort zählt auch bei stummem Rivalen als Fehlschlag.

**KM-1877 · IMP · Gemeinsame Verstärkung ohne wechselnden Gewinner**

> Zwei proportional verstärkte Darstellungen desselben Potentialpaares können entgegengesetzte Gewinner nicht zuverlässig auslösen.

*Lean:* `Research.Perception.EnsembleCompetition.shared_gain_fails` · *Geltung:* Jede Darstellung skaliert beide Potentiale mit demselben strikt positiven Faktor. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1875 · *Status:* bewiesen

*NERVA:* Wiederhergestellte Rekrutierung und Spezialisierung brauchen getrennte Kontrollen.

**KM-1878 · LAW · Lokale Übertragung von Gewichtsbudget**

> Eine Verschiebung von einem bestehenden Kontakt zum anderen erhält die Summe der beiden Gewichte.

*Lean:* `Research.Perception.EnsembleCompetition.same_budget` · *Geltung:* Additive Gewichtsübertragung zwischen genau zwei vorhandenen Afferenzen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G20 Funktionale Selbstorganisation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vergleichsarme können bei gleichem Kontaktinventar und Gewichtssumme unterschiedliche Verteilungen tragen.

**KM-1879 · SUF · Zulässige direkte Umverteilung**

> Ein nichtnegativer Transfer höchstens in Höhe des abgebenden Gewichts erhält die Nichtnegativität bei beiden Kontakten.

*Lean:* `Research.Perception.EnsembleCompetition.nonnegative_weights` · *Geltung:* Positive oder nullwertige Gewichte im lokalen Kontaktpaar. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-1878 · *Status:* bewiesen

*NERVA:* Für konstant aktive Kontakte ist eine zusätzliche strikt positive Untergrenze erforderlich.

**KM-1880 · IMP · Kein Effekt bei gleicher afferenter Aktivität**

> Sind die beiden Eingangsaktivitäten gleich, lässt eine budgetneutrale Verschiebung das lokale Potential gleich.

*Lean:* `Research.Perception.EnsembleCompetition.identical_afferents` · *Geltung:* Linearer Antrieb mit additivem gemeinsamen Anteil. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G20 Funktionale Selbstorganisation · *Hängt ab von:* KM-1878 · *Status:* bewiesen

*NERVA:* Eine lokale Übertragung des Gewichtsbudgets wirkt bei unterschiedlichen Eingangsaktivitäten selektiv.

**KM-1881 · LAW · Antisymmetrischer Kontrast der Empfänger**

> Die gerichtete Differenz gepaarter Empfänger ist die veränderte Gewichtsdifferenz mal der Differenz ihrer beiden Eingangsaktivitäten.

*Lean:* `Research.Perception.EnsembleCompetition.mirrored_margin` · *Geltung:* Spiegelbildliche Gewichte und gleicher gemeinsamer Beitrag je Präsentation. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-1878 · *Status:* bewiesen

*NERVA:* Die Transfergröße und der notwendige Eingangsgegensatz können getrennt gemessen werden.

**KM-1882 · LAW · Gemeinsame Trennung bei wechselndem Hintergrund**

> Beide Präsentationen besitzen genau dann eine gemeinsame Trennschwelle, wenn der Unterschied der gemeinsamen Beiträge unter der gerichteten Differenz liegt.

*Lean:* `Research.Perception.EnsembleCompetition.two_presentations` · *Geltung:* Zwei gespiegelte Empfänger und gespiegelte Eingänge mit je Präsentation gemeinsamen Antrieben. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-1875, KM-1881 · *Status:* bewiesen

*NERVA:* Abstand zwischen Ziel und Rivalen allein kann wechselnde Hintergründe nicht kompensieren.

**KM-1883 · NEC · Wirksamer Kontext muss unterscheidbar bleiben**

> Unterschiedliche Antworten auf dieselbe Cue setzen unterscheidbare codierte Zustände voraus.

*Lean:* `Research.Perception.ContextRouting.distinguishability_needed` · *Geltung:* Deterministische Fortsetzung als Funktion aus codiertem Zustand und Cue. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Ein beobachteter Wechsel bei gleicher Cue verlangt nach einer kausalen Spur des vorherigen Zustands.

**KM-1884 · LAW · Lokale Änderung verlangt Koaktivität**

> Ist die beobachtete Aktivität an einem Kontaktende null, bleibt das Gewicht bei der multiplikativen Lernregel gleich.

*Lean:* `Research.Perception.ContextRouting.no_unpaired_update` · *Geltung:* Additiver Hebbschritt proportional zum Produkt aus Lernrate, prä- und postsynaptischer Aktivität. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Versetzte, zeitlich ungepaarte Ereignisse dienen als Kontrolle für einen lokalen Erwerb.

**KM-1885 · LAW · Rekrutierung durch lokalen Kontextpfad**

> Selektiver Abruf in zwei Kontexten verlangt, dass beide direkten Cue-Antriebe unterschwellig bleiben und der jeweilige Kontextkontakt die verbleibende Schwellenlücke deckt.

*Lean:* `Research.Perception.ContextRouting.routed_iff` · *Geltung:* Je Kontext trägt nur der zugehörige präsynaptische Aktivitätszustand zum passenden Ausgang bei. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* KM-1875 · *Status:* bewiesen

*NERVA:* Beide vertauschten Zuordnungen brauchen einen eigenen Erfolgstest gegen denselben Cue-Antrieb.

**KM-1886 · SUF · Hebbscher Erwerb eines selektiven Abrufs**

> In einem symmetrischen Modell entsteht der beidseitige Abruf, wenn das erworbene Kontextgewicht die vorher unterschwellige Antwort zur Schwelle hebt.

*Lean:* `Research.Perception.ContextRouting.paired_suffices` · *Geltung:* Vergleich bei gleichen direkten Cue-Antrieben, gleichen initialen Kontaktgewichten und nichtnegativer initialer Kontextwirkung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* KM-1885 · *Status:* bewiesen

*NERVA:* Eine eingefrorene Vergleichsbedingung kann vorbestehenden Zugriff von der plausiblen Wirkung erworbener Kontakte trennen.

**KM-1887 · SUF · Selektiver Verlust beim Ausfall eines Kontextpfads**

> Die Unterbrechung eines beitragenden Kontextpfads verhindert seinen Abruf und lässt die Antwort über den anderen Pfad bestehen.

*Lean:* `Research.Perception.ContextRouting.cut_left` · *Geltung:* Direkte Antriebe, Kontextzustände und rechter Kontakt bleiben beim Eingriff gleich. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation, G12 Kausaler Wissenserwerb · *Hängt ab von:* KM-1885 · *Status:* bewiesen

*NERVA:* Eine kontrollierte Unterbrechung erlaubt es, Beitrag und Alternativpfad lokal zu überprüfen.

### 5.5 Forschungserkenntnisse

*Was ist möglich, was ist unmöglich, was ist notwendig?*

**Lean-Module:** — (diese Ebene ist dokumentarisch; die zugehörigen Aussagen stehen in den Ebenen 1–4)

**Quellen:** `research/findings/`

**KM-100 · LAW · Der Rahmen selbst erzwingt die Rahmenbedingungen**

> Die Einhaltung der lokalen Lernbedingungen ist im Forschungsbereich nicht zu *prüfen*, sondern strukturell nicht darstellbar: `advance` hat keinen Platz für eine externe Bewertung.

*Lean:* `Research.System` · *Geltung:* Der Rahmen; unabhängig von jeder konkreten Regel. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-001, KM-002 · *Erkenntnis:* `F-1` · *Status:* bewiesen

*NERVA:* R1-R4, R6, R8 sind keine Checkliste, sondern eine Eigenschaft der Form.

**KM-101 · NEC · Erhaltung ist bedingt, nicht universell**

> Die Erhaltung einer zuerst gelernten Assoziation beim Erwerb einer zweiten ist keine Eigenschaft des Prinzips 'lokal lernen', sondern an `rho·peak ≥ theta` geknüpft.

*Lean:* `Research.Tam.run_ab_wA_lt` · *Geltung:* Nur das TAM. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-066, KM-067 · *Erkenntnis:* `F-2` · *Status:* bewiesen

*NERVA:* Die Bedingung muss in der Rust-Konfiguration *sichergestellt* sein (A2).

**KM-102 · LAW · Der Meilenstein ist kein Artefakt der Klemm-Modellierung**

> Der Meilenstein gilt auch mit der weichen Landung, also der Regel, die die produktive Bibliothek tatsächlich verwendet.

*Lean:* `Research.Tam.soft_milestone` · *Geltung:* Nur das TAM mit weicher Landung. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G0 Stabilität, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-070 · *Erkenntnis:* `F-3` · *Status:* bewiesen

*NERVA:* Die zentrale Voraussetzung für die Übertragbarkeit auf NERVA.

**KM-103 · LAW · Spielraum an der Grenze**

> Unter der weichen Landung wird die obere Gewichtsschranke nie erreicht: es bleibt Raum für strukturelle Plastizität.

*Lean:* `Research.Tam.softUpdate_lt_max` · *Geltung:* Die weiche Landung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-072 · *Erkenntnis:* `F-4` · *Status:* bewiesen

*NERVA:* Der mathematische Spielraum, in dem R7 (strukturelle Anpassung) wirken könnte.

**KM-104 · IMP · 'Zwei große Kanäle' ist keine Assoziation**

> Die naive Formulierung von Selektivität ist durch ein System erfüllbar, das nur *eine* Erfahrung trägt; die verschärfte Form schließt das aus.

*Lean:* `Research.uniform_update_no_selectivity` · *Geltung:* Jedes `Research.System` mit gleichförmiger Kanalaktualisierung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-052 · *Erkenntnis:* `F-5` · *Status:* bewiesen

*NERVA:* Verhindert, dass die Erfolgsmeldung einer Größenmessung mit einer Fähigkeit verwechselt wird.

**KM-105 · LAW · Die Rückführungsbrücke**

> G0 ist global formuliert, impliziert aber eine lokale Aussage: die Schranke kann an jedem einzelnen Schritt geprüft werden.

*Lean:* `Research.G0_local_update_bound` · *Geltung:* Jedes `Research.System` mit `G0 s B`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-006, KM-042 · *Erkenntnis:* `F-6` · *Status:* bewiesen

*NERVA:* Erlaubt, eine lokale Rust-Regel gegen eine globale Zusage zu prüfen.

**KM-106 · NEC · G4 legt eine Randbedingung an die Umwelt fest**

> Vorhersage setzt beschäftigte Reizmessungen voraus: `|reading| ≤ B + err`.

*Lean:* `Research.G4_reading_bound` · *Geltung:* Jedes `Research.System` mit `G0 s B` und `G4 s err gap`. · *Annahmen:* A4 endliche Meßbarkeit · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-034 · *Erkenntnis:* `F-7` · *Status:* bewiesen

*NERVA:* Vor der Implementierung von G4 ist zu klären, wie die Umwelt begrenzt ist.

**KM-107 · LAW · Was Lokalität an Konsequenzen hat**

> Aus `Locality` folgt: keine *direkte* Kanalkreuzrede und vollständige Bestimmung der Aktualisierung durch die drei lokalen Größen.

*Lean:* `Research.Locality_no_cross_talk` · *Geltung:* Jedes `Research.System` mit `Locality`. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-044, KM-045 · *Erkenntnis:* `F-8` · *Status:* bewiesen

*NERVA:* Macht 'der Mechanismus ist lokal' zu einer im Experiment prüfbaren Eigenschaft.

**KM-108 · LAW · Der zweite Erwerb profitiert von der Kopplung, der erste leidet darunter**

> In der BCM-artigen Regel des TAM hängt der Lerndruck eines Kanals vom Gewicht des *anderen* Kanals ab: der zweite Erwerb fällt leichter, der erste wird geschwächt.

*Lean:* `Research.Tam.run_ab_wB_ge` · *Geltung:* Nur das TAM. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-074, KM-079 · *Erkenntnis:* `F-9` · *Status:* bewiesen

*NERVA:* Erklärt die Asymmetrie des Meilensteins und verweist auf die Kopplung (KM-082).

**KM-109 · IMP · Erhaltung über einen Schritt ist keine dauerhafte Speicherung**

> Im TAM gibt es unter `theta > 0` keine dauerhafte Erhaltung: der Inhalt des ersten Kanals fällt nach endlich vielen Schritten exakt auf null.

*Lean:* `Research.Tam.tam_no_durable_retention_A` · *Geltung:* Nur das TAM; unter `Params.Valid` und `theta > 0`. · *Annahmen:* A1 zulässige Parameter, A9 positive Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-076, KM-077, KM-078 · *Erkenntnis:* `F-10` · *Status:* bewiesen

*NERVA:* Trennt die Modellzusage von der Zeit — und benennt die offene Frage nach dauerhafter Speicherung (M-8).

**KM-110 · LAW · Lokalität impliziert keine Unabhängigkeit der Lernkanäle**

> Es gibt ein System, das `Locality` erfüllt und dennoch gekoppelte Lernkanäle hat: die Kopplung verläuft über die postsynaptische Aktivität und ist damit nicht *direkte* Kreuzrede.

*Lean:* `Research.Tam.locality_not_sufficient` · *Geltung:* Nur das TAM; allgemein: für `Locality` im Allgemeinen. · *Annahmen:* A6 Lokalität · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-065, KM-081, KM-082 · *Erkenntnis:* `F-11` · *Status:* bewiesen

*NERVA:* Erfordert die zusätzliche Forderung `ChannelIndependence` und den Mechanismus M-9.

### 5.6 Neue Mechanismen

*Was müssen wir entwickeln, damit das System seine Ziele erreicht?*

**Lean-Module:** — (diese Ebene ist dokumentarisch; die zugehörigen Aussagen stehen in den Ebenen 1–4)

**Quellen:** `research/mechanisms/`

**KM-120 · MEC · Kanalabhängige Lernregel**

> Eine Lernregel, die sich je Kanal unterscheidet, erlaubt selektive Assoziation; eine gleichförmige Regel nicht.

*Lean:* `Research.Tam.tamRule` · *Geltung:* Umgesetzt im TAM. · *Annahmen:* A6 Lokalität · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-052 · *Mechanismus:* `M-1` · *Status:* bewiesen

*NERVA:* Bereits im Modell umgesetzt; in NERVA durch Neuronentypen realisiert.

**KM-121 · MEC · Spurenerhaltung über Lernereignisse hinweg**

> Die präsynaptische Spur muss die Depressionsschwelle erreichen, damit der zuerst gelernte Kanal nicht deprimiert wird.

*Lean:* `Research.Tam.run_ab_wA_ge` · *Geltung:* Umgesetzt im TAM. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-066, KM-067 · *Mechanismus:* `M-2` · *Status:* bewiesen

*NERVA:* In Rust zu *sichern* — die Bedingung ist keine Konsequenz des Prinzips.

**KM-122 · MEC · Weiche Landung statt Klemmung**

> Eine stetige, monotone Landung erhält die Schranken ohne Quantisierung und trägt denselben Meilenstein.

*Lean:* `NERVA.softUpdate` · *Geltung:* Umgesetzt in der Produktivbibliothek. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-070, KM-084 · *Mechanismus:* `M-3` · *Status:* bewiesen

*NERVA:* Bereits in NERVA umgesetzt und im Modell nachgewiesen.

**KM-123 · MEC · Vorwärtsmodell-Kanal**

> Ein Kanal, der den letzten beobachteten Reiz auf den nächsten abbildet, könnte G4 tragen.

*Geltung:* Noch nicht konstruiert. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-034 · *Mechanismus:* `M-4` · *Status:* offen

*NERVA:* Der Kandidat für Vorhersage (ROADMAP M2.1).

**KM-124 · MEC · Merkmalsraum-Repräsentation**

> Repräsentation über einen Merkmalsvektor statt über einen skalaren Kanal könnte G6 erfüllen.

*Geltung:* Noch nicht konstruiert; die skalare Darstellung des TAM ist strukturell dagegen. · *Annahmen:* — · *Ziele:* G6 Generalisierung · *Hängt ab von:* KM-040 · *Mechanismus:* `M-5` · *Status:* offen

*NERVA:* Der Kandidat für Generalisierung (ROADMAP M2.2).

**KM-125 · MEC · Linearer Abruf**

> Ein linearer Abruf könnte G7 erfüllen.

*Geltung:* Noch nicht konstruiert. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-041 · *Mechanismus:* `M-6` · *Status:* offen

*NERVA:* Der Kandidat für Rekombination (ROADMAP M2.3).

**KM-126 · MEC · Strukturelle Kanalentstehung und -entfernung**

> Kanäle könnten bei wiederholter Aktivierung entstehen und bei anhaltender Inaktivität verschwinden.

*Geltung:* Der Rahmen erlaubt es strukturell; kein untersuchtes Modell macht davon Gebrauch. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-072, KM-103 · *Mechanismus:* `M-7` · *Status:* offen

*NERVA:* Der Kandidat für R7 (strukturelle Anpassungsfähigkeit) (ROADMAP M3.2).

**KM-127 · MEC · Dauerhafte Erhaltung**

> Die Depressionsdruck-Akkumulation muss umgangen oder kompensiert werden: durch nichtlinearen Depressionsdruck, reziproke Stabilisierung, getrennte Erwerbs- und Erhaltungsschwellen oder strukturelle Sicherung.

*Geltung:* Noch nicht konstruiert. · *Annahmen:* A1 zulässige Parameter, A9 positive Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-078, KM-109 · *Mechanismus:* `M-8` · *Status:* offen

*NERVA:* Die offene Frage hinter G2 in der Zeitdimension (ROADMAP M1.5).

**KM-128 · MEC · Kanalgetrennte postsynaptische Ziele**

> Kanalunabhängigkeit setzt voraus, dass die Kopplung über die postsynaptische Aktivität unterbrochen wird — etwa durch eigene postsynaptische Ziele je Kanal.

*Geltung:* Noch nicht konstruiert. · *Annahmen:* A6 Lokalität · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-082, KM-110 · *Mechanismus:* `M-9` · *Status:* offen

*NERVA:* Der Kandidat hinter der offenen Frage nach Kanalunabhängigkeit (ROADMAP M1.4).

**KM-130 · HYP · Hypothese: Konsolidierung ermöglicht dauerhafte Speicherung**

> Eine zeitlich verteilte, nichtlinear abklingende Konsolidierung könnte die Depressionsdruck-Akkumulation umgehen.

*Geltung:* Unbewiesen; ergibt sich aus der Struktur von KM-077. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-078, KM-127 · *Status:* offen

*NERVA:* Der naheliegendste Weg zu G2 in der Zeitdimension.

**KM-131 · HYP · Hypothese: die Kanalzuordnung kann emergieren**

> Die Zuordnung von Reiz zu Gedächtniskanal könnte aus lokalen Regeln entstehen, statt vorgegeben zu sein — sofern Kanalunabhängigkeit gesichert ist.

*Geltung:* Unbewiesen; die zentrale offene Frage des Forschungsbereichs. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-022, KM-128 · *Status:* offen

*NERVA:* Der Unterschied zwischen einem Lehrbuchmodell und NERVA (Leiterstufe 04).

**KM-132 · HYP · Hypothese: Vorhersage ohne überlernte Sequenz**

> G4 ist möglicherweise nur erreichbar, wenn die Umgebung als Sequenz vorhersehbar ist; die Bedingungen dafür sind noch nicht bestimmt.

*Geltung:* Unbewiesen; Ergebnis von KM-034 und KM-123. · *Annahmen:* A4 endliche Meßbarkeit · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-034, KM-123 · *Status:* offen

*NERVA:* Die wichtigere Frage als die Existenz einer Vorhersage (ROADMAP M2.1).

**KM-133 · HYP · Hypothese: Generalisierung braucht eine absolute Mindestdistanz**

> G6 ist von Nichtwissen nur unterscheidbar, wenn der geforderte Abstand nicht beliebig klein sein darf.

*Geltung:* Unbewiesen; folgt aus der Analyse von `LR-0007`. · *Annahmen:* — · *Ziele:* G6 Generalisierung · *Hängt ab von:* KM-040, KM-124 · *Status:* offen

*NERVA:* Die entscheidende offene Frage für G6 (ROADMAP M2.2).

**KM-251 · MEC · Lokal bestätigte Bildung verzögerter Afferenzen**

> Eine lokale Beobachtung erlaubt die Bildung zeitlich passender Afferenzen bei freier Kontaktquote.

*Lean:* `Research.RecruitedForecastGrowth.source_range_iff_confirmation` · *Geltung:* Ein Beobachtungspfad je Ziel, begrenzter Quellzeitindex und feste Leitungsverzögerungen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-246, KM-249 · *Mechanismus:* `M-10` · *Status:* bewiesen

*NERVA:* Bildet die Kandidaten im nativen Netz aus lokalen Ereignissen. Die Gewichte lernen aus späteren realen Ankünften.

**KM-265 · MEC · Eindeutige Abdeckung durch exklusive Quellen**

> Ein Pool aktiviert die durch exklusive Quellen erzwungenen Zellen, wenn sie alle beobachteten Quellen abdecken.

*Lean:* `Research.RecruitedUniqueCover.unique_irredundant_iff_forced_cover` · *Geltung:* Zellpool mit sichtbaren Quellen und vollständig eintreffenden positiven Stützen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-258, KM-261 · *Mechanismus:* `M-11` · *Status:* bewiesen

*NERVA:* Zählt die Kandidatenstützen pro Quelle und ermöglicht eindeutig rekombinierbare überlappende Erfahrungen.

<!-- END: generierter Teil -->
---

## 6 Was folgt aus was

Die fünf Ketten below sind der eigentliche Erkenntnisgehalt der Karte: sie
zeigen, wie aus einer Definition eine Aussage, aus einer Aussage ein Grenzfall
und aus dem Grenzfall ein neuer Mechanismus wird. Sie sind *handgeschrieben*,
nicht generiert — die Abhängigkeitsrichtung ist inhaltlich, nicht formal.

### Kette 1 — Vom Rahmen zum Meilenstein (Existenz)

*„Es gibt ein System, das die Meilensteinbedingung erfüllt."*

```text
KM-001  Systembegriff (advance : State → Obs → State)
  └─ KM-002  advance ist die einzige Zustandsänderung
      └─ KM-018  Lokalität in Meilensteinform
          ├─ KM-060  Das Zwei-Assoziations-Modell (TAM)
          │   └─ KM-065  Das TAM erfüllt Lokalität
          └─ KM-023  Die Meilenstein-Prädikate

KM-019  Skalenrelative Nichtentartung ──┐
KM-020  Gemeinsamer Erwerb und Abruf ───┼─ KM-068  Der erste Meilenstein ist erfüllbar
KM-021  Trennschärfe des Abrufs ────────┘        │
KM-066  Unter rho·peak < theta scheitert ─┐      ├─ KM-069  mit konkretem Parameterset
KM-067  Unter rho·peak ≥ theta gelingt ──┘      ├─ KM-070  Die weiche Landung trägt denselben Meilenstein
                                                  ├─ KM-074  Beide Assoziationen aus einer Lernhistorie
                                                  └─ KM-075  Gemeinsamer Meilenstein mit skalenrelativer Schwelle
```

**Was das bedeutet:** Der erste Meilenstein ist nicht angenommen, sondern
*erfüllbar* — es existiert ein konkretes Zustandsmodell und ein konkretes
Parameterset. Damit ist die erste Antwort auf die Frage „geht das überhaupt?"
gegeben. Allerdings: nur für das TAM, dessen Kanäle vorgegeben sind
(siehe Kette 3 und §7).

### Kette 2 — Die Unmöglichkeitsseite (Grenze)

*Bei positiver Depressionsschwelle kann eine lange Pause beide Gewichte löschen.*

```text
KM-060  Das TAM
  └─ KM-061  Die BCM-artige Lernregel
      └─ KM-062  Der postsynaptische Antrieb ist positiv
          └─ KM-076  Der Depressionsdruck kippt unterhalb der Schwelle
              └─ KM-077  Das Gewicht fällt linear gegen null
                  └─ KM-078  Das TAM speichert A nicht dauerhaft   [IMP]
                      └─ KM-109  F-10: Erhaltung über einen Schritt ist keine dauerhafte Speicherung
                          └─ KM-127  M-8: dauerhafte Erhaltung            [offen]
                              └─ KM-130  HYP: Konsolidierung ermöglicht dauerhafte Speicherung [offen]
```

**Erweiterung durch [LR-0061](investigations/LR-0061.md).** KM-556 und
KM-557 verallgemeinern den Verlust auf jede Vorgeschichte und alle
Gedächtniskanäle bei positiver Schwelle. Bei Schwelle null gilt G5, dafür
scheitert die Korrektur aus G9 (KM-558 bis KM-561). Für getrennt eintreffende
lokale Vorschläge zeigt das Kontaktpaar in KM-564 bis KM-566 einen
gemeinsamen positiven Fall.

### Kette 3 — Die Kopplung (Zweifel an der Modellierung)

*„Lokalität garantiert keine Unabhängigkeit der Lernkanäle."*

```text
KM-065  Das TAM erfüllt Lokalität
  └─ KM-079  Der Antrieb wächst streng mit dem fremden Kanal
      └─ KM-080  Die Aktualisierung von Kanal A folgt Kanal B
          └─ KM-081  Die Kanäle des TAM sind gekoppelt        [IMP]
              └─ KM-082  Das TAM erfüllt Kanalunabhängigkeit nicht   [IMP]
                  └─ KM-110  F-11: Lokalität impliziert keine Unabhängigkeit
                      └─ KM-128  M-9: kanalgetrennte postsynaptische Ziele  [offen]
                          └─ KM-131  HYP: die Kanalzuordnung kann emergieren [offen]
```

**Was das bedeutet:** Die wichtigste negative Erkenntnis des Forschungsbereichs.
Zwei Kanäle mit *derselben* lokalen Regel sind eben deshalb gekoppelt, weil der
postsynaptische Antrieb des einen Kanals den des anderen mitbestimmt. Lokalität
schließt damit eine globale Steuerung aus, aber sie schließt *Kreuzrede
zwischen Kanälen* nicht aus — und die ist für G3 (Assoziation) genau das
Problem. Die Kette endet deshalb in dem Mechanismus, der die fehlende Trennung
einführen soll (M-9), und in der Hypothese, dass die Zuordnung dann von selbst
entstehen kann (KM-131).

### Kette 4 — Die Rückführungsbrücke (Methodik)

*„Wie kommt eine lokale Behauptung zu einer globalen Aussage?"*

```text
KM-004  Reachable st
  └─ KM-006  Erreichbarkeit ist lokal abgeschlossen
      ├─ KM-010  G0 (Stabilität) → KM-024  G0 gilt lokal
      │                          → KM-042  Stabilität impliziert eine lokale Gewichtsschranke
      │                          → KM-043  Stabilität impliziert eine lokale Ausgabeschranke
      └─ KM-105  F-6: Die Rückführungsbrücke
```

**Was das bedeutet:** Der methodische Kern von SPEC §6. Weil die Erreichbarkeit
gegenüber einem lokalen Schritt abgeschlossen ist, genügt es, Eigenschaften an
*lokalen* Schritten zu zeigen, um sie über *alle* Reizfolgen auszuweisen. Damit
ist der Weg von der formalen Verifikation einzelner Regeln zu globalen Aussagen
über das System geebnet — und die Grenzen der Verifikation liegen an den
Annahmen, nicht an der Technik.

### Kette 5 — Die Lücken (Was fehlt)

```text
G4  Vorhersage
    KM-014 → KM-039  G4 setzt G1 voraus
             KM-034  G4 legt eine Randbedingung an die Umwelt fest
               └─ KM-123  M-4: Vorwärtsmodell-Kanal                     [offen]
                   └─ KM-132  HYP: Vorhersage ohne überlernte Sequenz    [offen]

G6  Generalisierung
    KM-016 → KM-040  G6 setzt G1 voraus
             └─ KM-124  M-5: Merkmalsraum-Repräsentation              [offen]
                 └─ KM-133  HYP: Generalisierung braucht eine absolute Mindestdistanz [offen]

G7  Rekombination
    KM-017 → KM-041  G7 setzt G1 voraus
             └─ KM-125  M-6: linearer Abruf                          [offen]

Strukturelle Plastizität
    KM-070  Die weiche Landung trägt denselben Meilenstein
      └─ KM-072  Die weiche Landung erreicht die obere Schranke nie      [IMP]
          └─ KM-103  F-4: Spielraum an der Grenze
              └─ KM-126  M-7: strukturelle Kanalentstehung/-entfernung  [offen]
```

**Was das bedeutet:** Für G4, G6 und G7 existiert jeweils die formale
Definition (Ebene 2) und jeweils die *notwendige* Bedingung (Ebene 3). Es
fehlt durchgehend die *hinreichende* Bedingung und damit der Mechanismus. Bei
G4 kommt eine zweite, unbequeme Randbedingung hinzu: G4 legt eine
Anforderung an die *Umwelt* fest, nicht an das System.

### Kette 6 — Die Gegenbeispiele (Nichtentartung)

```text
KM-011  G1 (Repräsentation)
  └─ KM-047  Eine konstante Antwort repräsentiert nichts        [IMP]
KM-012  G2 (Gedächtnis)
  ├─ KM-048  Ein eingefrorenes Gedächtnis ist kein Gedächtnis   [IMP]
  └─ KM-050  Das brüchige System erfüllt G2 nicht               [IMP]
KM-010  G0 (Stabilität)
  └─ KM-051  Das wachsende System erfüllt G0 nicht              [IMP]
KM-047 + KM-048
  └─ KM-049  Das unbewegliche System erfüllt weder G1 noch G2     [IMP]
KM-013  G3 (Assoziation)
  └─ KM-052  Gleichförmige Aktualisierung kann nicht assoziieren [IMP]
      └─ KM-104  F-5: „Zwei große Kanäle" ist keine Assoziation
          └─ KM-120  M-1: kanalabhängige Lernregel
```

**Was das bedeutet:** Die Sollzustände sind gegen die naheliegenden
Entartungen abgesichert. Ein System, das nichts tut, erfüllt weder G1 noch G2;
ein System, das unbegrenzt wächst, erfüllt G0 nicht. G3 verlangt *Selektivität*,
nicht bloß zwei große Kanäle.

### Kette 7 — Die weiche Landung (Robustheit)

```text
KM-068  Der erste Meilenstein ist erfüllbar
  └─ KM-070  Die weiche Landung trägt denselben Meilenstein
      ├─ KM-071  Die weiche Landung erhält die Schranken
      ├─ KM-072  Die weiche Landung erreicht die obere Schranke nie   [IMP]
      ├─ KM-073  Ohne Lerndruck bleibt ein Kanal unverändert
      ├─ KM-084  Die weiche Landung erhält die Schranken der Bibliothek
      │   └─ KM-085  Die Produktivregel erreicht die Schranke nie     [IMP]
      └─ KM-122  M-3: weiche Landung statt Klemmung
```

**Was das bedeutet:** Der Meilenstein ist kein Artefakt der Klemm-Modellierung
(KM-102 / F-3). Er wird von der Produktivregel getragen — mit der Einschränkung,
dass die Produktivregel die obere Schranke nie erreicht (KM-085). Das ist eine
Aussage über das *Verhalten*, nicht über die Modelltreue, und begründet die
Anforderung, beide Wege (Modell und Bibliothek) zu prüfen, bevor eine
numerische Aussage auf den produktiven Code übertragen wird.

### Querverbindungen

| Von | Nach | Art |
|---|---|---|
| KM-046 | KM-035 … KM-041 | Die Abhängigkeiten zwischen den Zielen sind azyklisch — die Ziele bilden ein *Diagramm*, keinen Zyklus. |
| KM-022 (Kanalunabhängigkeit) | KM-082, KM-144 | Die Definition des Zieles, dessen Verletzung KM-082 belegt; A5 ist *nicht* dasselbe wie Kanalunabhängigkeit. |
| KM-083 | KM-148 | Der Spurabfall der Bibliothek ist der des Modells — der Abgleich zwischen Modell und Produktivcode. |
| KM-024 | KM-010 | „G0 gilt lokal" macht die Stabilitätsaussage von der globalen zur lokalen Prüfung. |

---

## 7 Was dem System fehlt

Die Karte zeigt, was *nicht* bewiesen ist. Diese Liste ist die ehrliche
Bilanz des Forschungsbereichs.

### 7.1 Erreichbarkeit der Ziele

Die [Sollzustände](GOALS.md) und der [Bericht zur gemeinsamen Erreichbarkeit](investigations/LR-0061.md)
trennen überprüfte Modellfälle von offenen Fragen. Die neuen Spezifikationen
stehen in KM-527 bis KM-542. Die Kanten und Pfade sind in KM-598 und KM-599
geprüft.

| Frage | Befund | Grenze |
|---|---|---|
| Gemeinsamer Erwerb | KM-548 bis KM-553 | Einzelerfolge aus dem Start reichen nicht. |
| Zwei-Assoziations-Modell | KM-556 bis KM-561 | Die feste Schwelle lässt G5 und G9 nicht zugleich zu. |
| Getrennte lokale Vorschläge | KM-562 bis KM-566 | Das Routing der Vorschläge ist vorausgesetzt. |
| Arbeitsgedächtnis | KM-567 bis KM-572, KM-594 | Der sichtbare Code und die Abhängigkeiten begrenzen den Abruf. |
| Abstraktion, Kausalität und Exploration | KM-578 bis KM-585 | Die Eingangsmerkmale und Versuchsprotokolle sind festgelegt. |
| Zielbildung, Planung und Logik | KM-586 bis KM-591 | Die Folgerungen betreffen jeweils den angegebenen Test. |

Die gemeinsame Erreichbarkeit aller G0–G20 im nativen Netz bleibt offen.

### 7.2 Die zentrale strukturelle Lücke

Das TAM hat die Gedächtniskanäle **vorgegeben**: die Antwortfunktion
unterscheidet die Reize bereits nach ihrem Inhalt (A5 / KM-144). Damit ist
G3 im Modell nicht eigentlich *erworben*, sondern *eingebaut*. Die Leiterstufe
dieser Lücke ist:

```text
 01  Zwei vorgegebene Gedächtniskanäle          ← erreicht (Kette 1)
 02  Vollständiger sequenzieller A/B-Nachweis   ← erreicht (KM-074, KM-075)
 03  Unabhängige Reize mit überlappenden Eingängen
 04  Emergente Gedächtniszuordnung               ← offen (KM-131)
 05  Strukturelle Plastizität und Interferenz   ← offen (KM-126)
 06  Übertragung auf das Rust-Netzwerk
```

Die Stufen 03–05 sind genau die Mechanismen M-9 (KM-128), M-7 (KM-126) und
die Hypothesen KM-131, KM-130.

### 7.3 Annahmen ohne Absicherung in der Praxis

| Annahme | Katalogeintrag | Zustand in Rust |
|---|---|---|
| A2 `rho · peak ≥ theta` | KM-146 | **offen** — nicht explizit garantiert |
| A5 getrennte Kanäle | KM-144 | **offen** |
| A9 `theta > 0` | KM-147 | **offen** — `Params.Valid` erlaubt nur `0 ≤ theta` |
| A6 Lokalität | KM-143 | geprüft für isolierte Regeln, **offen** für die Kombination (KM-110) |

### 7.4 Offene Hypothesen

| Hypothese | Katalogeintrag | Hängt ab von |
|---|---|---|
| Konsolidierung ermöglicht dauerhafte Speicherung | KM-130 | KM-078, KM-127 |
| Die Kanalzuordnung kann emergieren | KM-131 | KM-022, KM-128 |
| Vorhersage ohne überlernte Sequenz | KM-132 | KM-034, KM-123 |
| Generalisierung braucht eine absolute Mindestdistanz | KM-133 | KM-040, KM-124 |

### 7.5 Offene Experimente

Die mathematischen Aussagen sind bewiesen, die *experimentelle* Bestätigung
steht aus: E-1 bis E-5 (Kern des Meilensteins), E-6 bis E-8 (Gegenexperimente
zu den negativen Ergebnissen aus Kette 2 und Kette 3). Siehe
`research/experiments/README.md`.

### 7.6 Was *nicht* fehlt

Der Rahmen selbst ist vollständig: KM-001 bis KM-007 definieren System, Schritt,
Reizmessung, Erreichbarkeit und lokale Regel und beweisen die Abgeschlossenheit
der Erreichbarkeit. Die Rahmenbedingungen R1–R4, R6 und R8 sind damit
**strukturell** nicht darstellbar (KM-001, KM-141), nicht bloß nicht geprüft.
Das ist die eine Aussage dieses Abschnitts, die bereits jetzt gilt.

---

## 8 Wie man hier weiterliest

Die Karte ist ein Index, kein Ersatz für die Dokumente. Die günstigste
Reihenfolge:

| Schritt | Dokument | Was man dort lernt |
|---|---|---|
| 1 | `research/SPEC.md` | Die Forschungsgrundsätze: Rahmenbedingungen, Methodik, Trennung von Lean und Rust. |
| 2 | `research/GOALS.md` | Was soll erreicht werden — die acht Sollzustände mit ihren Erfolgskriterien. |
| 3 | `research/findings/README.md` | Was bereits bekannt ist: F-1 bis F-11 im Klartext. |
| 4 | **diese Karte** | Wie die Erkenntnisse zusammenhängen: Ebenen, Kategorien, Ketten, Lücken. |
| 5 | `research/STATUS.md` | Was bewiesen ist, was widerlegt, was offen ist, wo der Engpass liegt. |
| 6 | `research/ROADMAP.md` | Was als Nächstes untersucht wird. |

Und wenn eine einzelne Aussage im Detail interessiert:

| Frage | Ort |
|---|---|
| Wie ist ein Sollzustand genau definiert? | `research/lean/Research/Goals.lean` |
| Welche Bedingung ist notwendig, und warum? | `research/lean/Research/Necessary.lean`, `Dependencies.lean` |
| Wie sieht das Modell aus? | `research/lean/Research/Model/` |
| Wie hängt das Modell an der Bibliotheksverifikation? | `research/lean/Research/NERVALink.lean` |
| Wo steht die vollständige Aussage? | `research/knowledge/catalog.yaml` (maschinenlesbar) |

### Pflege der Karte

Die Karte wird nicht von Hand gepflegt: `research/knowledge/catalog.yaml` ist
die Quelle der Wahrheit, `check_catalog.py` prüft sie gegen die Lean-Quellen
(Satzzahlen, Auflösbarkeit aller zitierten Lean-Namen) und gegen diese Datei
(gleiche Menge an Kennungen). Neue Aussagen entstehen daher immer zuerst im
Katalog und erscheinen danach hier.

---

*Stand: siehe `research/STATUS.md`. Nächste Meilensteine: siehe
`research/ROADMAP.md`.*
