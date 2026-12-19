/-
# NERVA Token — Das gemeinsame Metamodell

Der Forschungsplan (§3) legt sich **nicht** auf eine Architektur fest, sondern
beschreibt einen Lösungsraum über ein gemeinsames Modell

  `M = (G, S, F, R, P, L, D, H)`

mit der allgemeinen Neuronengleichung

  `aᵢ⁽ᵏ⁾   = Σⱼ gⱼᵢ⁽ᵏ⁾ · wⱼᵢ · yⱼ⁽ᵏ⁾`
  `sᵢ⁽ᵏ⁺¹⁾ = Fᵢ(sᵢ⁽ᵏ⁾, aᵢ⁽ᵏ⁾, x) + σᵢ · εᵢ⁽ᵏ⁾`
  `yᵢ⁽ᵏ⁺¹⁾ = φᵢ(sᵢ⁽ᵏ⁺¹⁾)`

Diese Datei formalisiert genau das und sonst nichts. Sie definiert **keine** neue
Neuronenphysik: die Aggregation ist das bestehende `gatedAggregate` aus
`Token.Routing.Gating`, die Schranke des Aggregats kommt aus `Token.Scaling.LoopGain`,
und die Terminierung ist `execute` aus `Token.Execution.Termination`. Die
Zustände sind reellwertig — der skalare Fall von `sᵢ ∈ ℝ^{dᵢ}`; die vektorielle
Fassung folgt komponentenweise.

Zentrale Sätze:

* `aggregate_static` — konstante Gates auf `1` machen das Routing statisch.
* `aggregate_eq_of_gates_eq` — hängen die Gates nicht vom Schritt ab, hängt das
  Aggregat nicht vom Schritt ab.
* `state_withNoise_eq_of_noiseScale_zero` — `σ = 0` macht die Verarbeitung
  deterministisch: jede Rauschrealisierung liefert denselben Zustand.
* `abs_state_sub_deterministicState_le` — beschränktes Rauschen verschiebt den
  Zustand höchstens um `σ`.
* `state_eq_of_outputs_eq` — ein zustandsloser Übergang hat kein internes
  Gedächtnis jenseits dessen, was der Readout offenlegt.
* `abs_aggregate_le_budget` — die bestehende Budgetschranke gilt im Metamodell.
* `step_withLearning` / `step_withDevelopment` — Lernen und Entwicklung wirken
  **zwischen** zwei Läufen, nicht innerhalb eines Schritts.
* `run_steps_le` — die interne Schleife endet garantiert nach höchstens `H`
  Schritten.
-/
import Mathlib
import NERVA.Core.Basic
import Token.Routing.Gating
import Token.Scaling.LoopGain
import Token.Execution.Termination

namespace NERVA.Token

noncomputable section

/-- Das gemeinsame Metamodell `M = (G, S, F, R, P, L, D, H)` des Forschungsplans
(§3). Die Komponenten sind bewusst Funktionen: jede Variante des Plans ersetzt
eine davon, nicht das Modell.

* `G` — Graph: `sources` (gerichtete Nachbarschaft) und `weights` (Magnituden).
* `S` — Zustandsraum: reellwertige Zustände `Neuron → ℝ`.
* `F` — `transition`: Zustandsübergang eines Neurons.
* `R` — `gates`: Routingfaktoren pro Schritt.
* `P` — `noiseScale` (`σ`) und `noise` (`ε`): stochastische Prozesse.
* `L` — `learning`: Lernmechanismus auf den Gewichten, **zwischen** zwei Läufen.
* `D` — `development`: strukturelle Entwicklung des Graphen, **zwischen** zwei Läufen.
* `H` — `halting`: hartes Schrittlimit der internen Schleife.
-/
structure MetaModel (Neuron Input : Type) where
  /-- `G`: Quellen jedes Neurons. -/
  sources : Neuron → Finset Neuron
  /-- `G`: Gewichtsmagnitude der Kante `j → i`. -/
  weights : Neuron → Neuron → Weight
  /-- `R`: Routing-Gate der Kante `j → i` im Schritt `k`. -/
  gates : ℕ → Neuron → Neuron → ℝ
  /-- `F`: Zustandsübergang `sᵢ⁽ᵏ⁺¹⁾ = Fᵢ(sᵢ⁽ᵏ⁾, aᵢ⁽ᵏ⁾, x)`. -/
  transition : Neuron → ℝ → ℝ → Input → ℝ
  /-- `φ`: Readout `yᵢ = φᵢ(sᵢ)`. -/
  readout : Neuron → ℝ → ℝ
  /-- `P`: Rauschstärke `σᵢ`. -/
  noiseScale : Neuron → ℝ
  /-- `P`: Rauschquelle `εᵢ⁽ᵏ⁾`. -/
  noise : ℕ → Neuron → ℝ
  /-- `L`: Lernmechanismus auf den Gewichten (zwischen zwei Läufen). -/
  learning : (Neuron → Neuron → Weight) → (Neuron → Neuron → Weight)
  /-- `D`: strukturelle Entwicklung des Graphen (zwischen zwei Läufen). -/
  development : (Neuron → Finset Neuron) → (Neuron → Finset Neuron)
  /-- `H`: hartes Schrittlimit der internen Schleife. -/
  halting : ℕ

/-- Ausgaben `y⁽ᵏ⁾ = φ(s⁽ᵏ⁾)` aller Neuronen. -/
def MetaModel.outputs {Neuron Input : Type} (m : MetaModel Neuron Input)
    (s : Neuron → ℝ) : Neuron → ℝ :=
  fun j => m.readout j (s j)

/-- Aggregat `aᵢ⁽ᵏ⁾ = Σⱼ gⱼᵢ⁽ᵏ⁾ wⱼᵢ yⱼ⁽ᵏ⁾` — das bestehende gated Aggregat. -/
def MetaModel.aggregate {Neuron Input : Type} (m : MetaModel Neuron Input) (k : ℕ)
    (s : Neuron → ℝ) (i : Neuron) : ℝ :=
  gatedAggregate (m.sources i) (m.gates k i) (m.weights i) (m.outputs s)

/-- Deterministischer Anteil des Zustandsübergangs: `Fᵢ(sᵢ, aᵢ, x)`. -/
def MetaModel.deterministicState {Neuron Input : Type} (m : MetaModel Neuron Input) (k : ℕ)
    (x : Input) (s : Neuron → ℝ) (i : Neuron) : ℝ :=
  m.transition i (s i) (m.aggregate k s i) x

/-- Zustand nach Schritt `k`: `Fᵢ(sᵢ, aᵢ, x) + σᵢ εᵢ⁽ᵏ⁾`. -/
def MetaModel.state {Neuron Input : Type} (m : MetaModel Neuron Input) (k : ℕ)
    (x : Input) (s : Neuron → ℝ) (i : Neuron) : ℝ :=
  m.deterministicState k x s i + m.noiseScale i * m.noise k i

/-- Ein interner Berechnungsschritt des gesamten Netzes. -/
def MetaModel.step {Neuron Input : Type} (m : MetaModel Neuron Input) (k : ℕ)
    (x : Input) (s : Neuron → ℝ) : Neuron → ℝ :=
  fun i => m.state k x s i

/-- Ersetzt die Rauschquelle `ε` und lässt alles andere unverändert. -/
def MetaModel.withNoise {Neuron Input : Type} (m : MetaModel Neuron Input)
    (ε : ℕ → Neuron → ℝ) : MetaModel Neuron Input :=
  { m with noise := ε }

/-- Ersetzt den Lernmechanismus `L` und lässt alles andere unverändert. -/
def MetaModel.withLearning {Neuron Input : Type} (m : MetaModel Neuron Input)
    (l : (Neuron → Neuron → Weight) → (Neuron → Neuron → Weight)) :
    MetaModel Neuron Input :=
  { m with learning := l }

/-- Ersetzt die strukturelle Entwicklung `D` und lässt alles andere unverändert. -/
def MetaModel.withDevelopment {Neuron Input : Type} (m : MetaModel Neuron Input)
    (d : (Neuron → Finset Neuron) → (Neuron → Finset Neuron)) : MetaModel Neuron Input :=
  { m with development := d }

/-- Ein Übergang ist **zustandslos**, wenn `F` sein Zustandsargument nicht liest. -/
def IsStateless {Neuron Input : Type} (m : MetaModel Neuron Input) : Prop :=
  ∀ (i : Neuron) (s s' a : ℝ) (x : Input), m.transition i s a x = m.transition i s' a x

/-- **Statisches Routing.** Stehen alle Gates auf `1`, ist das Aggregat exakt das
statische Aggregat — Soft-Routing mit Gate `1` ist kein eigener Mechanismus. -/
theorem MetaModel.aggregate_static {Neuron Input : Type} (m : MetaModel Neuron Input) (k : ℕ)
    (s : Neuron → ℝ) (i : Neuron) (h : ∀ j, m.gates k i j = 1) :
    m.aggregate k s i = staticAggregate (m.sources i) (m.weights i) (m.outputs s) := by
  unfold MetaModel.aggregate
  have hfun : m.gates k i = fun _ => 1 := funext h
  rw [hfun]
  exact gatedAggregate_static (m.sources i) (m.weights i) (m.outputs s)

/-- Hängen die Gates nicht vom Schritt ab, hängt das Aggregat nicht vom Schritt ab. -/
theorem MetaModel.aggregate_eq_of_gates_eq {Neuron Input : Type} (m : MetaModel Neuron Input)
    (k₁ k₂ : ℕ) (s : Neuron → ℝ) (i : Neuron)
    (h : ∀ j, m.gates k₁ i j = m.gates k₂ i j) :
    m.aggregate k₁ s i = m.aggregate k₂ s i := by
  unfold MetaModel.aggregate
  have hfun : m.gates k₁ i = m.gates k₂ i := funext h
  rw [hfun]

/-- Der deterministische Anteil hängt nicht von der Rauschquelle ab. -/
theorem MetaModel.deterministicState_withNoise {Neuron Input : Type}
    (m : MetaModel Neuron Input) (ε : ℕ → Neuron → ℝ) (k : ℕ) (x : Input)
    (s : Neuron → ℝ) (i : Neuron) :
    (m.withNoise ε).deterministicState k x s i = m.deterministicState k x s i := rfl

/-- **Determinismus.** Bei `σᵢ = 0` liefert jede Rauschrealisierung denselben
Zustand — die Verarbeitung ist dann deterministisch (Plan §3). -/
theorem MetaModel.state_withNoise_eq_of_noiseScale_zero {Neuron Input : Type}
    (m : MetaModel Neuron Input) (ε : ℕ → Neuron → ℝ) (k : ℕ) (x : Input)
    (s : Neuron → ℝ) (i : Neuron) (h : m.noiseScale i = 0) :
    (m.withNoise ε).state k x s i = m.state k x s i := by
  simp only [MetaModel.state, MetaModel.withNoise, h, zero_mul, add_zero]
  rfl

/-- Bei `σᵢ = 0` ist der Zustand exakt der deterministische Anteil. -/
theorem MetaModel.state_eq_deterministicState_of_noiseScale_zero {Neuron Input : Type}
    (m : MetaModel Neuron Input) (k : ℕ) (x : Input) (s : Neuron → ℝ) (i : Neuron)
    (h : m.noiseScale i = 0) :
    m.state k x s i = m.deterministicState k x s i := by
  simp [MetaModel.state, h]

/-- **Rauschschranke.** Bei `|ε| ≤ 1` verschiebt das Rauschen den Zustand höchstens
um `σᵢ` gegenüber der deterministischen Verarbeitung. -/
theorem MetaModel.abs_state_sub_deterministicState_le {Neuron Input : Type}
    (m : MetaModel Neuron Input) (k : ℕ) (x : Input) (s : Neuron → ℝ) (i : Neuron)
    (hσ : 0 ≤ m.noiseScale i) (hε : |m.noise k i| ≤ 1) :
    |m.state k x s i - m.deterministicState k x s i| ≤ m.noiseScale i := by
  rw [MetaModel.state, add_sub_cancel_left, abs_mul, abs_of_nonneg hσ]
  calc m.noiseScale i * |m.noise k i|
      ≤ m.noiseScale i * 1 := mul_le_mul_of_nonneg_left hε hσ
    _ = m.noiseScale i := mul_one _

/-- **Zustandslosigkeit.** Liest `F` den Zustand nicht, hängt der nächste Zustand nur
noch davon ab, was der Readout vom aktuellen Zustand offenlegt: es gibt kein
internes Gedächtnis jenseits der Ausgaben (Plan §3). -/
theorem MetaModel.state_eq_of_outputs_eq {Neuron Input : Type} (m : MetaModel Neuron Input)
    (k : ℕ) (x : Input) (s s' : Neuron → ℝ) (i : Neuron) (hstateless : IsStateless m)
    (hout : ∀ j, m.outputs s j = m.outputs s' j) :
    m.state k x s i = m.state k x s' i := by
  have hagg : m.aggregate k s i = m.aggregate k s' i := by
    unfold MetaModel.aggregate
    have hfun : m.outputs s = m.outputs s' := funext hout
    rw [hfun]
  have hdet : m.deterministicState k x s i = m.deterministicState k x s' i := by
    unfold MetaModel.deterministicState
    rw [hagg]
    exact hstateless i (s i) (s' i) (m.aggregate k s' i) x
  unfold MetaModel.state
  rw [hdet]

/-- **Budgetschranke im Metamodell.** Gültige Gates, beschränkte Ausgaben und ein
beschränktes Budget der eingehenden Gewichte beschränken das Aggregat — direkt aus
`Token.Scaling.LoopGain` übernommen, nicht neu bewiesen. -/
theorem MetaModel.abs_aggregate_le_budget {Neuron Input : Type} (m : MetaModel Neuron Input)
    (k : ℕ) (s : Neuron → ℝ) (i : Neuron)
    (hg : ∀ j ∈ m.sources i, IsGate (m.gates k i j))
    (M : ℝ) (hM : 0 ≤ M) (hy : ∀ j ∈ m.sources i, |m.outputs s j| ≤ M)
    (B : ℝ) (hB : incomingBudget (m.sources i) (m.weights i) ≤ B) :
    |m.aggregate k s i| ≤ B * M :=
  abs_gatedAggregate_le_budget (m.sources i) (m.gates k i) (m.weights i) (m.outputs s)
    hg M hM hy B hB

/-- Lernen wirkt **zwischen** zwei Läufen: ein Schritt hängt nicht von `L` ab. -/
theorem MetaModel.step_withLearning {Neuron Input : Type} (m : MetaModel Neuron Input)
    (l : (Neuron → Neuron → Weight) → (Neuron → Neuron → Weight)) (k : ℕ) (x : Input)
    (s : Neuron → ℝ) :
    (m.withLearning l).step k x s = m.step k x s := rfl

/-- Entwicklung wirkt **zwischen** zwei Läufen: ein Schritt hängt nicht von `D` ab. -/
theorem MetaModel.step_withDevelopment {Neuron Input : Type} (m : MetaModel Neuron Input)
    (d : (Neuron → Finset Neuron) → (Neuron → Finset Neuron)) (k : ℕ) (x : Input)
    (s : Neuron → ℝ) :
    (m.withDevelopment d).step k x s = m.step k x s := rfl

/-- Zustand eines Laufs: interner Schrittzähler und neuronale Zustände. -/
abbrev RunState (Neuron : Type) := ℕ × (Neuron → ℝ)

/-- Ein Schritt eines Laufs: der Zähler läuft weiter, die Zustände werden
fortgeschrieben. -/
def MetaModel.runStep {Neuron Input : Type} (m : MetaModel Neuron Input) (x : Input) :
    RunState Neuron → RunState Neuron
  | (k, s) => (k + 1, m.step k x s)

/-- Ein Lauf der internen Schleife mit dem harten Limit `H`. -/
def MetaModel.run {Neuron Input : Type} (m : MetaModel Neuron Input) (x : Input)
    (keepGoing : RunState Neuron → Bool) (s : Neuron → ℝ) : Run (RunState Neuron) :=
  execute m.halting (m.runStep x) keepGoing (0, s)

/-- **Garantierte Terminierung.** Kein Lauf des Metamodells führt mehr Schritte aus
als `H` — unabhängig von der Abbruchentscheidung des Hosts. -/
theorem MetaModel.run_steps_le {Neuron Input : Type} (m : MetaModel Neuron Input) (x : Input)
    (keepGoing : RunState Neuron → Bool) (s : Neuron → ℝ) :
    (m.run x keepGoing s).steps ≤ m.halting :=
  execute_steps_le m.halting (m.runStep x) keepGoing (0, s)

/-- Im Fixed-Modus schöpft ein Lauf das Limit `H` exakt aus. -/
theorem MetaModel.run_fixed_steps {Neuron Input : Type} (m : MetaModel Neuron Input) (x : Input)
    (s : Neuron → ℝ) :
    (m.run x (fun _ => true) s).steps = m.halting :=
  execute_fixed_steps m.halting (m.runStep x) (0, s)

end
end NERVA.Token
