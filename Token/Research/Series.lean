/-
# NERVA Token — Forschungsreihen, Testaufgaben und Forschungsfragen

Der Forschungsplan (§4, §6) teilt die Untersuchung in einzelne Reihen mit je
**einer** kontrollierten Veränderung, in Testaufgaben und in mathematische
Fragestellungen. Diese Datei macht diese drei Kataloge maschinenlesbar und
prüft die Zählungen des Plans per `decide`.

Wichtig: Der Plan verlangt ausdrücklich, auch **negative** Ergebnisse zu
dokumentieren — eine Reihe, deren Variante keinen messbaren Vorteil bringt, ist
ein Ergebnis, kein Fehlschlag. Diese Datei enthält deshalb keine Bewertung und
keine Rangfolge, sondern nur den Raum, in dem gemessen wird.

Die Zuordnung, welche Reihe bereits durch ein Modul in `Token` oder durch das
Framework abgedeckt ist, steht in `Token/README.md`.
-/
import Mathlib

namespace NERVA.Token

/-- **Forschungsreihen** (Plan §6) mit ihrer kontrollierten Veränderung. -/
inductive ResearchSeries
  /-- R01 — Neuronenphysik: zustandslos, zustandsbehaftet, biologisch. -/
  | neuronPhysics
  /-- R02 — Topologie: Feedforward, zyklisch, lateral. -/
  | topology
  /-- R03 — Wiederverwendung: 1, 2, 4, 8, 16 interne Schritte. -/
  | reuse
  /-- R04 — Routing: fest, Soft, Hard, stochastisch. -/
  | routing
  /-- R05 — Gedächtnis: Attention, Zustände, Hybrid. -/
  | memory
  /-- R06 — Lernregeln: global, lokal, kombiniert. -/
  | learningRules
  /-- R07 — Neurogenese: fest, aktivitäts-, fehlerabhängig. -/
  | neurogenesis
  /-- R08 — Pruning: unterschiedliche Auswahlregeln. -/
  | pruning
  /-- R09 — Rauschen: ohne, konstant, abnehmend, adaptiv. -/
  | noise
  /-- R10 — Trainingsphasen: einstufig gegen dreiphasig. -/
  | phases
  /-- R11 — Stabilität: Normalisierung und Gewichtsgrenzen. -/
  | stability
  /-- R12 — Skalierung: Neuronen, Synapsen, Datenmenge. -/
  | scaling
  /-- R13 — Kombinationen: Wechselwirkungen erfolgreicher Varianten. -/
  | combinations
  /-- R14 — Effizienz: CPU, GPU, Sparse, Dense. -/
  | efficiency
  /-- R15 — Gesamtvergleich: NERVA gegen Transformer und RNN. -/
  | comparison
  deriving DecidableEq

/-- Katalog der Forschungsreihen. -/
def researchSeries : List ResearchSeries :=
  [.neuronPhysics, .topology, .reuse, .routing, .memory, .learningRules, .neurogenesis,
    .pruning, .noise, .phases, .stability, .scaling, .combinations, .efficiency, .comparison]

theorem researchSeries_length : researchSeries.length = 15 := by decide

theorem researchSeries_complete : ∀ s : ResearchSeries, s ∈ researchSeries := by
  intro s
  cases s <;> decide

theorem researchSeries_nodup : researchSeries.Nodup := by decide

/-- **Testaufgaben** (Plan §6) und was sie untersuchen. -/
inductive TestTask
  /-- XOR: nichtlineare Ausdrucksstärke. -/
  | xor
  /-- Parität: mehrstufige Verarbeitung. -/
  | parity
  /-- Musterfortsetzung: generative Fähigkeiten. -/
  | patternContinuation
  /-- Kopieraufgabe: Gedächtnis. -/
  | copy
  /-- Associative Recall: gezielter Informationsabruf. -/
  | associativeRecall
  /-- Delayed Recall: Langzeitkontext. -/
  | delayedRecall
  /-- Verschachtelte Klammern: strukturelle Verarbeitung. -/
  | nestedBrackets
  /-- Addition: algorithmische Generalisierung. -/
  | addition
  /-- Zeichenbasierte Sprache: grundlegende Sprachmodellierung. -/
  | characterLanguage
  /-- Tokenbasierte Sprache: realistische Sprachmodellierung. -/
  | tokenLanguage
  /-- Ungesehene Kombinationen: Generalisierung statt Auswendiglernen. -/
  | unseenCombinations
  /-- Wiederholungsanalyse: Generationskollaps und Textschleifen. -/
  | repetitionAnalysis
  deriving DecidableEq

/-- Katalog der Testaufgaben. -/
def testTasks : List TestTask :=
  [.xor, .parity, .patternContinuation, .copy, .associativeRecall, .delayedRecall,
    .nestedBrackets, .addition, .characterLanguage, .tokenLanguage, .unseenCombinations,
    .repetitionAnalysis]

theorem testTasks_length : testTasks.length = 12 := by decide

theorem testTasks_complete : ∀ t : TestTask, t ∈ testTasks := by
  intro t
  cases t <;> decide

theorem testTasks_nodup : testTasks.Nodup := by decide

/-- **Mathematische Forschungsbereiche** (Plan §4) mit ihrer Fragestellung. -/
inductive ResearchQuestion
  /-- Ausdrucksstärke: welche Funktionen kann das Netz darstellen? -/
  | expressivity
  /-- Parameterwiederverwendung: wann ersetzen Zyklen zusätzliche Neuronen? -/
  | parameterReuse
  /-- Konvergenz: stabilisieren sich die internen Zustände? -/
  | convergence
  /-- Stabilität: können Signale unkontrolliert anwachsen? -/
  | stability
  /-- Gradienten: verschwinden oder explodieren Gradienten? -/
  | gradients
  /-- Informationsverlust: wie viel Kontext bleibt erhalten? -/
  | informationLoss
  /-- Stochastik: wann verbessert Rauschen die Generalisierung? -/
  | stochasticity
  /-- Neurogenese: wann erhöht ein neues Neuron die Kapazität? -/
  | neurogenesis
  /-- Plastizität: wie beeinflussen sich lokale und globale Lernregeln? -/
  | plasticity
  /-- Skalierung: wie verändern sich Kosten und Kapazität? -/
  | scaling
  /-- Terminierung: endet jede interne Berechnung garantiert? -/
  | termination
  /-- Effizienz: wie viele Operationen werden tatsächlich benötigt? -/
  | efficiency
  deriving DecidableEq

/-- Katalog der mathematischen Forschungsbereiche. -/
def researchQuestions : List ResearchQuestion :=
  [.expressivity, .parameterReuse, .convergence, .stability, .gradients, .informationLoss,
    .stochasticity, .neurogenesis, .plasticity, .scaling, .termination, .efficiency]

theorem researchQuestions_length : researchQuestions.length = 12 := by decide

theorem researchQuestions_complete : ∀ q : ResearchQuestion, q ∈ researchQuestions := by
  intro q
  cases q <;> decide

theorem researchQuestions_nodup : researchQuestions.Nodup := by decide

end NERVA.Token
