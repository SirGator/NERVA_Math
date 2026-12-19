/-
# NERVA Token — Der Variantenraum des Forschungsplans

Der Forschungsplan (§2) legt sich **nicht** auf eine Architektur fest, sondern
beschreibt einen erweiterbaren Lösungsraum aus neun Kategorien. Diese Datei
macht diesen Raum maschinenlesbar: jede Variante ist ein Konstruktor, die
Zählungen sind `decide`-Beweise und damit gegen die Tabellen des Plans prüfbar.

Zwei Dinge sind hier ausdrücklich **nicht** behauptet:

* Der Plan hält fest, dass nicht alle Varianten unabhängig oder miteinander
  kompatibel sind. Diese Datei kodiert **keine** Kompatibilitätsaussagen.
* Die Zusammenfassung des Plans nennt 110 Varianten; die Tabellen in §2 listen
  jedoch 111 (13 + 12 + 13 + 12 + 12 + 13 + 13 + 10 + 13). Formalisiert ist der
  Tabellenbestand, also 111 — siehe `variants_length`.

Jede Kategorie hat eine explizite Liste, deren Länge, Vollständigkeit und
Duplikatfreiheit per `decide` bewiesen sind. Die Listen sind damit der
maschinenlesbare Katalog, gegen den eine Forschungsreihe ihre Varianten wählt.

Die Katalogisierung ersetzt keine Implementierung: welche Variante bereits im
Framework oder in `Token` abgedeckt ist, steht in `Token/README.md`.
-/
import Mathlib

namespace NERVA.Token

/-- **A — Aufbau des neuronalen Netzes** (Plan §2.A). -/
inductive StructureVariant
  /-- A1: klassische Feedforward-Schichten. -/
  | feedforward
  /-- A2: zyklische Schichten. -/
  | cyclic
  /-- A3: laterale Verbindungen. -/
  | lateral
  /-- A4: Rückwärtsverbindungen. -/
  | backward
  /-- A5: Selbstverbindungen. -/
  | selfConnection
  /-- A6: Sprungverbindungen. -/
  | skip
  /-- A7: frei vernetzter Graph. -/
  | freeGraph
  /-- A8: dünn besetzter Graph. -/
  | sparse
  /-- A9: wiederholbare NERVA-Blöcke. -/
  | repeatableBlocks
  /-- A10: hierarchische NERVA-Blöcke. -/
  | hierarchicalBlocks
  /-- A11: Transformer-NERVA-Hybrid. -/
  | transformerHybrid
  /-- A12: dynamisch wachsende Topologie. -/
  | growingTopology
  /-- A13: trainierbare Verbindungsstruktur. -/
  | trainableStructure
  deriving DecidableEq

/-- **B — Neuronenphysik** (Plan §2.B). Burst, Rebound, Refraktärzeit und
chemische Modulation sind bewusst keine Pflichtbestandteile, sondern höchstens
Vergleichsvarianten. -/
inductive NeuronVariant
  /-- B1: klassisches zustandsloses Neuron. -/
  | stateless
  /-- B2: kontinuierliches Neuron mit internem Zustand. -/
  | continuousState
  /-- B3: Neuron mit mehreren Zustandsvariablen. -/
  | multiState
  /-- B4: eingangsspezifische Verarbeitung. -/
  | inputSpecific
  /-- B5: erregende und hemmende Neuronen. -/
  | excitatoryInhibitory
  /-- B6: frei vorzeichenbehaftete Synapsen. -/
  | signedSynapses
  /-- B7: trainierbarer zeitlicher Zerfall. -/
  | trainableDecay
  /-- B8: trainierbare Aktivierungsfunktion. -/
  | trainableActivation
  /-- B9: neuronale Gates. -/
  | neuronalGates
  /-- B10: vereinfachtes Membranpotenzial. -/
  | simplifiedMembrane
  /-- B11: Spiking-Neuronen als Referenz. -/
  | spikingReference
  /-- B12: biologische Dynamik als optionale Referenz. -/
  | biologicalReference
  deriving DecidableEq

/-- **C — Informationsverarbeitung** (Plan §2.C). -/
inductive ProcessingVariant
  /-- C1: feste Berechnungstiefe. -/
  | fixedDepth
  /-- C2: variable Berechnungstiefe. -/
  | variableDepth
  /-- C3: Mehrfachverwendung einzelner Neuronen. -/
  | neuronReuse
  /-- C4: Wiederholung ganzer Schichten. -/
  | layerRepetition
  /-- C5: Wiederholung ganzer Blöcke. -/
  | blockRepetition
  /-- C6: deterministisches Routing. -/
  | deterministicRouting
  /-- C7: stochastisches Routing. -/
  | stochasticRouting
  /-- C8: kontinuierliches Soft-Routing. -/
  | softRouting
  /-- C9: diskretes Hard-Routing. -/
  | hardRouting
  /-- C10: Top-k-Routing. -/
  | topK
  /-- C11: aktivitätsabhängiges Routing. -/
  | activityRouting
  /-- C12: eingabeabhängige Berechnungstiefe. -/
  | inputDependentDepth
  /-- C13: erlernbare Abbruchbedingung. -/
  | learnedHalting
  deriving DecidableEq

/-- **D — Kontext und Gedächtnis** (Plan §2.D). -/
inductive ContextVariant
  /-- D1: Causal Self-Attention. -/
  | causalSelfAttention
  /-- D2: Multi-Head Attention. -/
  | multiHeadAttention
  /-- D3: Grouped-Query Attention. -/
  | groupedQueryAttention
  /-- D4: Sliding-Window Attention. -/
  | slidingWindowAttention
  /-- D5: lineare Attention. -/
  | linearAttention
  /-- D6: persistente neuronale Zustände. -/
  | persistentStates
  /-- D7: Zustände nur innerhalb eines Tokens. -/
  | tokenLocalStates
  /-- D8: trainierbare Gedächtniszustände. -/
  | trainableMemory
  /-- D9: hybrides Gedächtnis aus Attention und Zuständen. -/
  | hybridMemory
  /-- D10: KV-Cache. -/
  | kvCache
  /-- D11: komprimierter Kontextspeicher. -/
  | compressedContext
  /-- D12: RoPE-Positionskodierung. -/
  | rope
  deriving DecidableEq

/-- **E — Lernmechanismen** (Plan §2.E). -/
inductive LearningVariant
  /-- E1: klassische Backpropagation. -/
  | backprop
  /-- E2: Backpropagation Through Time. -/
  | bptt
  /-- E3: lokales Hebb-Lernen. -/
  | hebb
  /-- E4: Oja-Lernregel. -/
  | oja
  /-- E5: STDP als Referenz. -/
  | stdp
  /-- E6: lokale Vorhersagefehler. -/
  | localPredictionError
  /-- E7: globale Next-Token-Loss. -/
  | nextTokenLoss
  /-- E8: Kombination lokaler und globaler Lernregeln. -/
  | localGlobalCombination
  /-- E9: trainierbare Lernregeln. -/
  | trainableRules
  /-- E10: unterschiedliche Lernraten pro Neuron. -/
  | perNeuronLearningRate
  /-- E11: unterschiedliche Plastizität pro Synapse. -/
  | perSynapsePlasticity
  /-- E12: selbstüberwachtes Pretraining. -/
  | selfSupervised
  deriving DecidableEq

/-- **F — Strukturelle Entwicklung** (Plan §2.F). -/
inductive DevelopmentVariant
  /-- F1: feste Topologie. -/
  | fixedTopology
  /-- F2: aktivitätsabhängige Neurogenese. -/
  | activityNeurogenesis
  /-- F3: fehlerabhängige Neurogenese. -/
  | errorNeurogenesis
  /-- F4: stochastische Neurogenese. -/
  | stochasticNeurogenesis
  /-- F5: gradientenabhängige Neurogenese. -/
  | gradientNeurogenesis
  /-- F6: Aufteilung bestehender Neuronen. -/
  | neuronSplitting
  /-- F7: Zusammenführung redundanter Neuronen. -/
  | neuronMerging
  /-- F8: Synapsenwachstum. -/
  | synapseGrowth
  /-- F9: aktivitätsabhängiges Pruning. -/
  | activityPruning
  /-- F10: gradientenabhängiges Pruning. -/
  | gradientPruning
  /-- F11: dynamische Sparse Connectivity. -/
  | dynamicSparsity
  /-- F12: ressourcenabhängiges Wachstum. -/
  | resourceDrivenGrowth
  /-- F13: Konsolidierung der Topologie. -/
  | consolidation
  deriving DecidableEq

/-- **G — Stochastik und Rauschen** (Plan §2.G). -/
inductive StochasticVariant
  /-- G1: vollständig deterministische Verarbeitung. -/
  | deterministic
  /-- G2: Gaußsches neuronales Rauschen. -/
  | gaussianNoise
  /-- G3: gleichverteiltes Rauschen. -/
  | uniformNoise
  /-- G4: aktivitätsabhängiges Rauschen. -/
  | activityNoise
  /-- G5: Rauschen auf Synapsengewichten. -/
  | weightNoise
  /-- G6: Dropout. -/
  | dropout
  /-- G7: DropConnect. -/
  | dropConnect
  /-- G8: stochastische Gates. -/
  | stochasticGates
  /-- G9: stochastische Strukturbildung. -/
  | stochasticStructure
  /-- G10: trainierbare Rauschstärke. -/
  | trainableNoise
  /-- G11: abnehmendes Rauschen während des Trainings. -/
  | decayingNoise
  /-- G12: Temperature und Token-Sampling. -/
  | temperatureSampling
  /-- G13: Top-k- und Top-p-Sampling. -/
  | topKTopPSampling
  deriving DecidableEq

/-- **H — Trainingsphasen** (Plan §2.H). -/
inductive PhaseVariant
  /-- H1: klassisches einstufiges Pretraining. -/
  | singleStage
  /-- H2: Entwicklungsphase mit Neurogenese. -/
  | development
  /-- H3: Konsolidierungsphase. -/
  | consolidation
  /-- H4: Fine-Tuning mit fester Topologie. -/
  | fineTuning
  /-- H5: abnehmende Plastizität. -/
  | decayingPlasticity
  /-- H6: abnehmende Verarbeitungsdynamik. -/
  | decayingDynamics
  /-- H7: abnehmende Stochastik. -/
  | decayingStochasticity
  /-- H8: leistungsabhängige Phasenübergänge. -/
  | qualityDrivenTransitions
  /-- H9: ressourcenabhängige Phasenübergänge. -/
  | resourceDrivenTransitions
  /-- H10: unterschiedliche Trainingsregeln pro Phase. -/
  | perPhaseRules
  deriving DecidableEq

/-- **I — Stabilisierung und Skalierung** (Plan §2.I). -/
inductive StabilizationVariant
  /-- I1: RMSNorm. -/
  | rmsNorm
  /-- I2: LayerNorm. -/
  | layerNorm
  /-- I3: Residual Connections. -/
  | residual
  /-- I4: eingehende Gewichtsbudgets. -/
  | incomingBudget
  /-- I5: spektrale Normalisierung. -/
  | spectralNorm
  /-- I6: Gradient Clipping. -/
  | gradientClipping
  /-- I7: automatische Amplitudenkalibrierung. -/
  | amplitudeCalibration
  /-- I8: dynamische Antriebsschranken. -/
  | dynamicDriveBounds
  /-- I9: Lipschitz-beschränkte Zustandsübergänge. -/
  | lipschitzTransitions
  /-- I10: automatische Skalierungsfunktionen. -/
  | scalingFunctions
  /-- I11: adaptive Lernraten. -/
  | adaptiveLearningRates
  /-- I12: Beschränkung der Verbindungsanzahl. -/
  | connectionLimits
  /-- I13: garantierte Terminierung. -/
  | guaranteedTermination
  deriving DecidableEq

/-- Eine Variante des Forschungsraums (Plan §2). -/
inductive Variant
  /-- Variante aus Kategorie A. -/
  | structure (v : StructureVariant)
  /-- Variante aus Kategorie B. -/
  | neuron (v : NeuronVariant)
  /-- Variante aus Kategorie C. -/
  | processing (v : ProcessingVariant)
  /-- Variante aus Kategorie D. -/
  | context (v : ContextVariant)
  /-- Variante aus Kategorie E. -/
  | learning (v : LearningVariant)
  /-- Variante aus Kategorie F. -/
  | development (v : DevelopmentVariant)
  /-- Variante aus Kategorie G. -/
  | stochastic (v : StochasticVariant)
  /-- Variante aus Kategorie H. -/
  | phase (v : PhaseVariant)
  /-- Variante aus Kategorie I. -/
  | stabilization (v : StabilizationVariant)
  deriving DecidableEq

/-- Katalog der Kategorie A. -/
def structureVariants : List StructureVariant :=
  [.feedforward, .cyclic, .lateral, .backward, .selfConnection, .skip, .freeGraph, .sparse,
    .repeatableBlocks, .hierarchicalBlocks, .transformerHybrid, .growingTopology,
    .trainableStructure]

theorem structureVariants_length : structureVariants.length = 13 := by decide

theorem structureVariants_complete : ∀ v : StructureVariant, v ∈ structureVariants := by
  intro v
  cases v <;> decide

/-- Katalog der Kategorie B. -/
def neuronVariants : List NeuronVariant :=
  [.stateless, .continuousState, .multiState, .inputSpecific, .excitatoryInhibitory,
    .signedSynapses, .trainableDecay, .trainableActivation, .neuronalGates,
    .simplifiedMembrane, .spikingReference, .biologicalReference]

theorem neuronVariants_length : neuronVariants.length = 12 := by decide

theorem neuronVariants_complete : ∀ v : NeuronVariant, v ∈ neuronVariants := by
  intro v
  cases v <;> decide

/-- Katalog der Kategorie C. -/
def processingVariants : List ProcessingVariant :=
  [.fixedDepth, .variableDepth, .neuronReuse, .layerRepetition, .blockRepetition,
    .deterministicRouting, .stochasticRouting, .softRouting, .hardRouting, .topK,
    .activityRouting, .inputDependentDepth, .learnedHalting]

theorem processingVariants_length : processingVariants.length = 13 := by decide

theorem processingVariants_complete : ∀ v : ProcessingVariant, v ∈ processingVariants := by
  intro v
  cases v <;> decide

/-- Katalog der Kategorie D. -/
def contextVariants : List ContextVariant :=
  [.causalSelfAttention, .multiHeadAttention, .groupedQueryAttention, .slidingWindowAttention,
    .linearAttention, .persistentStates, .tokenLocalStates, .trainableMemory, .hybridMemory,
    .kvCache, .compressedContext, .rope]

theorem contextVariants_length : contextVariants.length = 12 := by decide

theorem contextVariants_complete : ∀ v : ContextVariant, v ∈ contextVariants := by
  intro v
  cases v <;> decide

/-- Katalog der Kategorie E. -/
def learningVariants : List LearningVariant :=
  [.backprop, .bptt, .hebb, .oja, .stdp, .localPredictionError, .nextTokenLoss,
    .localGlobalCombination, .trainableRules, .perNeuronLearningRate, .perSynapsePlasticity,
    .selfSupervised]

theorem learningVariants_length : learningVariants.length = 12 := by decide

theorem learningVariants_complete : ∀ v : LearningVariant, v ∈ learningVariants := by
  intro v
  cases v <;> decide

/-- Katalog der Kategorie F. -/
def developmentVariants : List DevelopmentVariant :=
  [.fixedTopology, .activityNeurogenesis, .errorNeurogenesis, .stochasticNeurogenesis,
    .gradientNeurogenesis, .neuronSplitting, .neuronMerging, .synapseGrowth, .activityPruning,
    .gradientPruning, .dynamicSparsity, .resourceDrivenGrowth, .consolidation]

theorem developmentVariants_length : developmentVariants.length = 13 := by decide

theorem developmentVariants_complete : ∀ v : DevelopmentVariant, v ∈ developmentVariants := by
  intro v
  cases v <;> decide

/-- Katalog der Kategorie G. -/
def stochasticVariants : List StochasticVariant :=
  [.deterministic, .gaussianNoise, .uniformNoise, .activityNoise, .weightNoise, .dropout,
    .dropConnect, .stochasticGates, .stochasticStructure, .trainableNoise, .decayingNoise,
    .temperatureSampling, .topKTopPSampling]

theorem stochasticVariants_length : stochasticVariants.length = 13 := by decide

theorem stochasticVariants_complete : ∀ v : StochasticVariant, v ∈ stochasticVariants := by
  intro v
  cases v <;> decide

/-- Katalog der Kategorie H. -/
def phaseVariants : List PhaseVariant :=
  [.singleStage, .development, .consolidation, .fineTuning, .decayingPlasticity,
    .decayingDynamics, .decayingStochasticity, .qualityDrivenTransitions,
    .resourceDrivenTransitions, .perPhaseRules]

theorem phaseVariants_length : phaseVariants.length = 10 := by decide

theorem phaseVariants_complete : ∀ v : PhaseVariant, v ∈ phaseVariants := by
  intro v
  cases v <;> decide

/-- Katalog der Kategorie I. -/
def stabilizationVariants : List StabilizationVariant :=
  [.rmsNorm, .layerNorm, .residual, .incomingBudget, .spectralNorm, .gradientClipping,
    .amplitudeCalibration, .dynamicDriveBounds, .lipschitzTransitions, .scalingFunctions,
    .adaptiveLearningRates, .connectionLimits, .guaranteedTermination]

theorem stabilizationVariants_length : stabilizationVariants.length = 13 := by decide

theorem stabilizationVariants_complete : ∀ v : StabilizationVariant, v ∈ stabilizationVariants := by
  intro v
  cases v <;> decide

/-- Der vollständige Variantenraum des Plans. -/
def variants : List Variant :=
  structureVariants.map Variant.structure ++ neuronVariants.map Variant.neuron
    ++ processingVariants.map Variant.processing ++ contextVariants.map Variant.context
    ++ learningVariants.map Variant.learning ++ developmentVariants.map Variant.development
    ++ stochasticVariants.map Variant.stochastic ++ phaseVariants.map Variant.phase
    ++ stabilizationVariants.map Variant.stabilization

/-- Der Variantenraum umfasst 111 Varianten: die Tabellen in §2 listen
13 + 12 + 13 + 12 + 12 + 13 + 13 + 10 + 13, die Zusammenfassung des Plans nennt 110. -/
theorem variants_length : variants.length = 111 := by decide

/-- Der Katalog enthält jede Variante des Plans. -/
theorem variants_complete : ∀ v : Variant, v ∈ variants := by
  intro v
  rcases v with w | w | w | w | w | w | w | w | w <;> cases w <;> decide

/-- Der Katalog enthält keine Variante doppelt. -/
theorem variants_nodup : variants.Nodup := by decide

end NERVA.Token
