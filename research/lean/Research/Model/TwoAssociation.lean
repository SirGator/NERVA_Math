/-
# NERVA Research — Das Zwei-Assoziations-Modell (TAM)

Das kleinste mathematische Modell, das den ersten Forschungsmeilenstein (SPEC §8)
trägt:

```
Acquisition(A) ∧ Acquisition(B) ∧ Retention(A nach B)
             ∧ Selectivity ∧ Stability ∧ Locality
```

**Was das Modell ist.** Zwei Gedächtniskanäle (`A`, `B`), zwei präsynaptische
Spuren und ein gemeinsamer postsynaptischer Antrieb. Die Lernregel ist eine
BCM-artige Regel

```
Δw = η · y · (x − θ),      y = x_A·w_A + x_B·w_B + d
```

mit einer Begrenzung der Gewichte auf `[0, wMax]`.

**Warum dieses Modell.** Es ist das kleinste System, das überhaupt *zwei*
unabhängige Assoziationen tragen kann: eine Assoziation braucht einen eigenen
Kanal, und die Trennung der Kanäle braucht eine *kanalabhängige* Regel (siehe
`Research.Counterexamples.uniform_update_no_selectivity`).

**Was hier bewiesen wird.**

| Satz | Inhalt |
|---|---|
| `tam_locality` | die Regel ist lokal: **eine** Funktion für alle Kanäle |
| `tam_invariant` | alle erreichbaren Zustände liegen im stabilen Bereich |
| `milestone_two_association` | der Meilenstein gilt — für konkrete, erfüllbare Parameter |
| `retention_requires_trace_survival` | **notwendige Bedingung**: die Spur muss die Depressionsschwelle überleben |
| `retention_fails_without_trace_survival` | **Unmöglichkeitsaussage** ohne diese Bedingung |

**Die zentrale Erkenntnis.** Der Meilenstein ist nicht „irgendwie" erreichbar,
sondern an eine *quantitative* Bedingung geknüpft: Wenn die präsynaptische Spur
zwischen zwei Lernereignissen unter die Depressionsschwelle `θ` fällt, wird
die zuerst gelernte Assoziation *zerstört*. Erhaltung und Neuerwerb stehen
damit in einem echten Trade-off — nicht in einer Mißverständlichkeit.

Siehe `research/experiments/README.md` und die Untersuchung `LR-0005`.
-/
import Research.Goals

namespace Research
namespace Tam

noncomputable section

/-! ## Beobachtungen -/

/-- Die Reize des Modells. `idle` ist „kein Reiz"; `both` liefert beide
Spuren gleichzeitig. -/
inductive Obs where
  /-- Kein Reiz. -/
  | idle
  /-- Reiz A. -/
  | a
  /-- Reiz B. -/
  | b
  /-- Beide Reize gleichzeitig. -/
  | both
  deriving DecidableEq

/-! ## Zustand -/

/-- Der Zustand des Modells: zwei präsynaptische Spuren und zwei Gewichte. -/
structure State where
  /-- Die präsynaptische Spur des Kanals A. -/
  xA : ℝ
  /-- Die präsynaptische Spur des Kanals B. -/
  xB : ℝ
  /-- Das Gewicht des Kanals A. -/
  wA : ℝ
  /-- Das gewicht des Kanals B. -/
  wB : ℝ

/-! ## Parameter -/

/-- Die Parameter des Modells.

* `eta` — Lernrate.
* `rho` — Spurabfall pro Schritt (`0 < rho < 1`).
* `peak` — Spuramplitude nach einem Reiz.
* `theta` — Depressionsschwelle.
* `d` — postsynaptische Basistriebkraft.
* `wMax` — obere Gewichtsschranke. -/
structure Params where
  /-- Lernrate. -/
  eta : ℝ
  /-- Spurabfall. -/
  rho : ℝ
  /-- Spuramplitude. -/
  peak : ℝ
  /-- Depressionsschwelle. -/
  theta : ℝ
  /-- Basistriebkraft. -/
  d : ℝ
  /-- Obere Gewichtsschranke. -/
  wMax : ℝ

/-- **Die Zulässigkeitsbedingungen der Parameter.** -/
def Params.Valid (p : Params) : Prop :=
  0 < p.eta ∧ 0 < p.rho ∧ p.rho < 1 ∧ 0 ≤ p.theta ∧ p.theta < p.peak ∧
    0 < p.d ∧ 0 < p.wMax

/-- Die Parameter des Meilensteinmodells: Lernrate 1, Spurabfall 1/2, Amplitude
1, Schwelle 1/2, Basistrieb 1, Schranke 1.

Damit gilt `rho · peak = theta` — die Spur *überlebt* die Schwelle genau. -/
def milestoneParams : Params :=
  { eta := 1, rho := 1 / 2, peak := 1, theta := 1 / 2, d := 1, wMax := 1 }

/-! ## Der lokale Schritt -/

/-- Die präsynaptische Spur des Kanals A nach dem Reiz `o`. -/
def State.traceA (st : State) (p : Params) (o : Obs) : ℝ :=
  match o with
  | .idle => p.rho * st.xA
  | .a => p.peak
  | .b => p.rho * st.xA
  | .both => p.peak

/-- Die präsynaptische Spur des Kanals B nach dem Reiz `o`. -/
def State.traceB (st : State) (p : Params) (o : Obs) : ℝ :=
  match o with
  | .idle => p.rho * st.xB
  | .a => p.rho * st.xB
  | .b => p.peak
  | .both => p.peak

/-- Der postsynaptische Antrieb. Er ist die *einzige* Kopplung zwischen den
Kanälen — und sie ist symmetrisch: kein Kanal ist bevorzugt. -/
def State.drive (st : State) (p : Params) (o : Obs) : ℝ :=
  st.traceA p o * st.wA + st.traceB p o * st.wB + p.d

/-- Der Lerndruck eines Kanals. `pre` ist die präsynaptische Aktivität. -/
def State.delta (st : State) (p : Params) (o : Obs) (pre : ℝ) : ℝ :=
  p.eta * st.drive p o * (pre - p.theta)

/-- Die Begrenzung eines Gewichts auf `[lo, hi]`. -/
def clamp (lo hi x : ℝ) : ℝ := max lo (min hi x)

/-- Der elementare Schritt des Modells. -/
def State.advance (st : State) (p : Params) (o : Obs) : State :=
  { xA := st.traceA p o
    xB := st.traceB p o
    wA := clamp 0 p.wMax (st.wA + st.delta p o (st.traceA p o))
    wB := clamp 0 p.wMax (st.wB + st.delta p o (st.traceB p o)) }

/-! ## Das System -/

/-- Das Zwei-Assoziations-Modell als System im Sinne von `Research.System`.

**Hinweis.** `system` ist bewusst ein `abbrev` und kein `def`: dadurch ist
`(system p).State` schon bei *instance*-Transparenz reduzierbar auf `Tam.State`.
Das erlaubt, die Projektionen des Systems in Beweisen direkt zu verwenden,
ohne den Defeq-Beweis jedes Mal von Hand führen zu müssen. -/
abbrev system (p : Params) : System Obs :=
  { State := State
    initial := { xA := 0, xB := 0, wA := 0, wB := 0 }
    advance := fun st o => st.advance p o
    reading := fun o => match o with
      | .idle => 0
      | .a => 1
      | .b => 2
      | .both => 3
    respond := fun st o => match o with
      | .idle => 0
      | .a => st.wA
      | .b => st.wB
      | .both => st.wA + st.wB
    memory := fun st k => match k with
      | 0 => st.wA
      | 1 => st.wB
      | (_ + 2) => 0
    readout := fun st => st.wA + st.wB }

/-! ## Die lokale Regel -/

/-- Die präsynaptische Aktivität *eines* Kanals. Für Kanäle außerhalb von `A`
und `B` wird die Schwelle gewählt — damit ist die Aktualisierung dieser Kanäle
identisch null, unabhängig vom Zustand. -/
def tamPre (p : Params) : State → Obs → Channel → ℝ :=
  fun st o k => match k with
    | 0 => st.traceA p o
    | 1 => st.traceB p o
    | (_ + 2) => p.theta

/-- Die postsynaptische Aktivität. -/
def tamPost (p : Params) : State → Obs → ℝ := fun st o => st.drive p o

/-- **Die lokale Lernregel** — *eine* Funktion für alle Kanäle.

Die Regel liest genau drei Größen: die präsynaptische Aktivität des Kanals, die
postsynaptische Aktivität und das eigene Gewicht. Weitere Eingaben — ein
globaler Fehler, ein Label, ein Zustand anderer Kanäle — kommen nicht vor. -/
def tamRule (p : Params) : ℝ → ℝ → ℝ → ℝ :=
  fun pre post w => clamp 0 p.wMax (w + p.eta * post * (pre - p.theta)) - w

/-! ## Zugriffe auf die Zulässigkeitsbedingungen -/

theorem Params.eta_pos (p : Params) (hp : p.Valid) : 0 < p.eta := hp.1
theorem Params.rho_pos (p : Params) (hp : p.Valid) : 0 < p.rho := hp.2.1
theorem Params.rho_lt_one (p : Params) (hp : p.Valid) : p.rho < 1 := hp.2.2.1
theorem Params.theta_nonneg (p : Params) (hp : p.Valid) : 0 ≤ p.theta := hp.2.2.2.1
theorem Params.theta_lt_peak (p : Params) (hp : p.Valid) : p.theta < p.peak := hp.2.2.2.2.1
theorem Params.peak_pos (p : Params) (hp : p.Valid) : 0 < p.peak := by
  have h1 : 0 ≤ p.theta := Params.theta_nonneg p hp
  have h2 : p.theta < p.peak := Params.theta_lt_peak p hp
  linarith
theorem Params.d_pos (p : Params) (hp : p.Valid) : 0 < p.d := hp.2.2.2.2.2.1
theorem Params.wMax_pos (p : Params) (hp : p.Valid) : 0 < p.wMax := hp.2.2.2.2.2.2

/-! ## Die Mindeststärke des Erwerbs -/

/-- Die Stärke, die beim Erwerb einer Assoziation garantiert erreicht wird:
das Minimum aus der oberen Gewichtsschranke und dem Lerndruck des ersten
Schritts. -/
def Params.gap (p : Params) : ℝ := min p.wMax (p.eta * p.d * (p.peak - p.theta))

/-- Die erworbene Stärke ist positiv. -/
theorem Params.gap_pos (p : Params) (hp : p.Valid) : 0 < p.gap := by
  have h1 : 0 < p.eta * p.d := mul_pos (Params.eta_pos p hp) (Params.d_pos p hp)
  have h2 : 0 < p.peak - p.theta := by linarith [Params.theta_lt_peak p hp]
  have h3 : 0 < p.eta * p.d * (p.peak - p.theta) := mul_pos h1 h2
  exact lt_min_iff.mpr ⟨Params.wMax_pos p hp, h3⟩

/-- Die erworbene Stärke überschreitet die Gewichtsschranke nicht. -/
theorem Params.gap_le_wMax (p : Params) (_hp : p.Valid) : p.gap ≤ p.wMax :=
  min_le_left _ _

/-! ## Die Begrenzung `clamp` -/

/-- Die Begrenzung liegt über der unteren Schranke. -/
theorem clamp_ge_lo {lo hi x : ℝ} : lo ≤ clamp lo hi x := by
  unfold clamp
  exact le_max_left lo (min hi x)

/-- Die Begrenzung liegt unter der oberen Schranke. -/
theorem clamp_le_hi {lo hi x : ℝ} (h : lo ≤ hi) : clamp lo hi x ≤ hi := by
  unfold clamp
  calc max lo (min hi x) ≤ max hi (min hi x) := max_le_max_right (min hi x) h
    _ = hi := max_eq_left (min_le_left hi x)

/-- Liegt `x` im Intervall, so ändert die Begrenzung nichts. -/
theorem clamp_eq_self {lo hi x : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) : clamp lo hi x = x := by
  unfold clamp
  rw [min_eq_right h2, max_eq_right h1]

/-- Ist `x` positiv, so ist `clamp 0 hi x = min hi x`. -/
theorem clamp_eq_min_of_pos {hi x : ℝ} (hhi : 0 ≤ hi) (hx : 0 < x) :
    clamp 0 hi x = min hi x := by
  unfold clamp
  rw [max_eq_right (le_min hhi (le_of_lt hx))]

/-- Ist `x` nicht positiv, so ist `clamp 0 hi x = 0`. -/
theorem clamp_eq_zero_of_nonpos {hi x : ℝ} (hhi : 0 ≤ hi) (hx : x ≤ 0) :
    clamp 0 hi x = 0 := by
  unfold clamp
  rw [min_eq_right (by linarith), max_eq_left hx]

/-- Die Begrenzung erhöht ein Gewicht nicht, wenn der Lerndruck positiv ist. -/
theorem clamp_ge_self {hi x d : ℝ} (h0 : 0 ≤ x) (hhi : x ≤ hi) (hd : 0 ≤ d) :
    x ≤ clamp 0 hi (x + d) := by
  have hpos : 0 ≤ x + d := by linarith
  unfold clamp
  by_cases h : x + d ≤ hi
  · rw [min_eq_right h, max_eq_right hpos]
    linarith
  · rw [min_eq_left (le_of_not_ge h), max_eq_right (le_trans h0 hhi)]
    exact hhi

/-- Die Begrenzung senkt ein Gewicht, wenn der Lerndruck negativ ist. -/
theorem clamp_lt_self {hi x d : ℝ} (hhi : x ≤ hi) (hd : d < 0) (hpos : 0 < x) :
    clamp 0 hi (x + d) < x := by
  have hlt : x + d < x := by linarith
  have hle : x + d ≤ hi := by linarith
  unfold clamp
  by_cases h : 0 ≤ x + d
  · rw [min_eq_right hle, max_eq_right h]
    exact hlt
  · rw [min_eq_right hle, max_eq_left (le_of_not_ge h)]
    exact hpos

/-! ## Die Invariante -/

/-- Die Invariante der Spuren. -/
def State.TraceInv (st : State) (p : Params) : Prop :=
  0 ≤ st.xA ∧ st.xA ≤ p.peak ∧ 0 ≤ st.xB ∧ st.xB ≤ p.peak

/-- Die Invariante der Gewichte. -/
def State.WeightInv (st : State) (p : Params) : Prop :=
  0 ≤ st.wA ∧ st.wA ≤ p.wMax ∧ 0 ≤ st.wB ∧ st.wB ≤ p.wMax

/-- Die Invariante des Modells: alle Größen liegen im zulässigen Bereich. -/
def State.Inv (st : State) (p : Params) : Prop :=
  st.TraceInv p ∧ st.WeightInv p

/-- Eine abklingende Spur bleibt im Bereich. -/
theorem rho_mul_mem {p : Params} (hp : p.Valid) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ p.peak) :
    0 ≤ p.rho * x ∧ p.rho * x ≤ p.peak := by
  have hρ : 0 < p.rho := Params.rho_pos p hp
  have hpk : 0 < p.peak := Params.peak_pos p hp
  have hρ1 : p.rho < 1 := Params.rho_lt_one p hp
  constructor
  · exact mul_nonneg (le_of_lt hρ) h0
  · have h2 : p.rho * x ≤ p.rho * p.peak := mul_le_mul_of_nonneg_left h1 (le_of_lt hρ)
    have h3 : p.rho * p.peak < p.peak := by
      have h := mul_lt_mul_of_pos_right hρ1 hpk
      simpa using h
    linarith

/-- Die Spur des Kanals A bleibt im Bereich. -/
theorem traceA_mem {p : Params} (hp : p.Valid) {st : State} (h : st.TraceInv p) {o : Obs} :
    0 ≤ st.traceA p o ∧ st.traceA p o ≤ p.peak := by
  have hpk : 0 < p.peak := Params.peak_pos p hp
  cases o with
  | idle => exact rho_mul_mem hp h.1 h.2.1
  | a =>
      show 0 ≤ p.peak ∧ p.peak ≤ p.peak
      exact ⟨le_of_lt hpk, le_refl p.peak⟩
  | b => exact rho_mul_mem hp h.1 h.2.1
  | both =>
      show 0 ≤ p.peak ∧ p.peak ≤ p.peak
      exact ⟨le_of_lt hpk, le_refl p.peak⟩

/-- Die Spur des Kanals B bleibt im Bereich. -/
theorem traceB_mem {p : Params} (hp : p.Valid) {st : State} (h : st.TraceInv p) {o : Obs} :
    0 ≤ st.traceB p o ∧ st.traceB p o ≤ p.peak := by
  have hpk : 0 < p.peak := Params.peak_pos p hp
  cases o with
  | idle => exact rho_mul_mem hp h.2.2.1 h.2.2.2
  | a => exact rho_mul_mem hp h.2.2.1 h.2.2.2
  | b =>
      show 0 ≤ p.peak ∧ p.peak ≤ p.peak
      exact ⟨le_of_lt hpk, le_refl p.peak⟩
  | both =>
      show 0 ≤ p.peak ∧ p.peak ≤ p.peak
      exact ⟨le_of_lt hpk, le_refl p.peak⟩

/-- Der postsynaptische Antrieb ist nichtnegativ — und wegen der Basistriebkraft
sogar positiv. -/
theorem drive_pos {p : Params} (hp : p.Valid) {st : State} (h : st.Inv p) {o : Obs} :
    0 < st.drive p o := by
  have htrA := traceA_mem hp h.1 (o := o)
  have htrB := traceB_mem hp h.1 (o := o)
  have h1 : 0 ≤ st.traceA p o * st.wA := mul_nonneg htrA.1 h.2.1
  have h2 : 0 ≤ st.traceB p o * st.wB := mul_nonneg htrB.1 h.2.2.2.1
  unfold State.drive
  linarith [Params.d_pos p hp]

/-- Der Schritt erhält die Invariante. -/
theorem advance_inv {p : Params} (hp : p.Valid) {st : State} (h : st.Inv p) {o : Obs} :
    (st.advance p o).Inv p := by
  have htrA := traceA_mem hp h.1 (o := o)
  have htrB := traceB_mem hp h.1 (o := o)
  have hwm : 0 ≤ p.wMax := le_of_lt (Params.wMax_pos p hp)
  refine ⟨⟨htrA.1, htrA.2, htrB.1, htrB.2⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact clamp_ge_lo
  · exact clamp_le_hi hwm
  · exact clamp_ge_lo
  · exact clamp_le_hi hwm

/-- Der Anfangszustand erfüllt die Invariante. -/
theorem initial_inv {p : Params} (hp : p.Valid) : (system p).initial.Inv p := by
  change ({ xA := 0, xB := 0, wA := 0, wB := 0 } : State).Inv p
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals linarith [Params.peak_pos p hp, Params.wMax_pos p hp]

/-! ## Die Zustandsfolge -/

/-- Die Zustandsfolge des Modells: die wiederholte Anwendung des elementaren
Schritts auf eine Reizfolge. -/
def State.runList (st : State) (p : Params) (e : List Obs) : State :=
  List.foldl (fun st o => st.advance p o) st e

theorem runList_nil (st : State) (p : Params) : st.runList p [] = st := by
  unfold State.runList
  simp

theorem runList_cons (st : State) (p : Params) (o : Obs) (e : List Obs) :
    st.runList p (o :: e) = (st.advance p o).runList p e := by
  unfold State.runList
  rw [List.foldl_cons]

theorem runList_singleton (st : State) (p : Params) (o : Obs) :
    st.runList p [o] = st.advance p o := by
  rw [runList_cons, runList_nil]

/-- Die Zustandsfolge des Modells ist die des Systems. -/
theorem system_run_eq (p : Params) (e : List Obs) :
    (system p).run e = (system p).initial.runList p e := by
  unfold System.run System.runFrom State.runList
  rfl

/-- Die Invariante gilt nach jeder Reizfolge. -/
theorem inv_runList {p : Params} (hp : p.Valid) :
    ∀ (st : State) (e : List Obs), st.Inv p → (st.runList p e).Inv p := by
  intro st e
  induction e generalizing st with
  | nil => intro h; exact h
  | cons o e ih =>
      intro h
      rw [runList_cons]
      exact ih _ (advance_inv hp h)

/-- **Die Invariante gilt in jedem erreichbaren Zustand.**

Das ist die Grundlage von G0: die Beschränktheit der Gewichte ist keine
Annahme, sondern eine Eigenschaft des Modells. -/
theorem inv_reachable {p : Params} (hp : p.Valid) {st : State}
    (hr : (system p).Reachable st) : st.Inv p := by
  obtain ⟨e, he⟩ := hr
  have he' : (system p).run e = st := he
  rw [system_run_eq] at he'
  rw [← he']
  exact inv_runList hp _ _ (initial_inv hp)

/-! ## Die Zugriffe des Systems auf den Zustand -/

theorem mem0 (p : Params) (st : State) : (system p).memory st 0 = st.wA := by simp
theorem mem1 (p : Params) (st : State) : (system p).memory st 1 = st.wB := by simp
theorem memOther (p : Params) (st : State) (k : ℕ) :
    (system p).memory st (k + 2) = 0 := by rfl
theorem respIdle (p : Params) (st : State) : (system p).respond st .idle = 0 := by simp
theorem respA (p : Params) (st : State) : (system p).respond st .a = st.wA := by simp
theorem respB (p : Params) (st : State) : (system p).respond st .b = st.wB := by simp
theorem respBoth (p : Params) (st : State) :
    (system p).respond st .both = st.wA + st.wB := by simp
theorem readoutSum (p : Params) (st : State) :
    (system p).readout st = st.wA + st.wB := by simp

/-! ## Der Erwerb einer Assoziation -/

/-- Der erste Schritt beim Reiz `a`: Kanal A wächst, Kanal B bleibt bei Null. -/
theorem advance_initial_a (p : Params) (hp : p.Valid) :
    ({ xA := 0, xB := 0, wA := 0, wB := 0 } : State).advance p .a =
      { xA := p.peak, xB := 0, wA := p.gap, wB := 0 } := by
  have hwm : 0 ≤ p.wMax := le_of_lt (Params.wMax_pos p hp)
  have hpos : 0 < p.eta * p.d * (p.peak - p.theta) := by
    have h1 : 0 < p.eta * p.d := mul_pos (Params.eta_pos p hp) (Params.d_pos p hp)
    have h2 : 0 < p.peak - p.theta := by linarith [Params.theta_lt_peak p hp]
    exact mul_pos h1 h2
  have hnonpos : p.eta * p.d * (0 - p.theta) ≤ 0 := by
    have h1 : 0 ≤ p.eta * p.d :=
      mul_nonneg (le_of_lt (Params.eta_pos p hp)) (le_of_lt (Params.d_pos p hp))
    have h2 : 0 - p.theta ≤ 0 := by linarith [Params.theta_nonneg p hp]
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  simp only [State.advance, State.traceA, State.traceB, State.drive, State.delta,
    mul_zero, add_zero, zero_add]
  rw [clamp_eq_min_of_pos hwm hpos, clamp_eq_zero_of_nonpos hwm hnonpos]
  rfl

/-- Der erste Schritt beim Reiz `b`: symmetrisch. -/
theorem advance_initial_b (p : Params) (hp : p.Valid) :
    ({ xA := 0, xB := 0, wA := 0, wB := 0 } : State).advance p .b =
      { xA := 0, xB := p.peak, wA := 0, wB := p.gap } := by
  have hwm : 0 ≤ p.wMax := le_of_lt (Params.wMax_pos p hp)
  have hpos : 0 < p.eta * p.d * (p.peak - p.theta) := by
    have h1 : 0 < p.eta * p.d := mul_pos (Params.eta_pos p hp) (Params.d_pos p hp)
    have h2 : 0 < p.peak - p.theta := by linarith [Params.theta_lt_peak p hp]
    exact mul_pos h1 h2
  have hnonpos : p.eta * p.d * (0 - p.theta) ≤ 0 := by
    have h1 : 0 ≤ p.eta * p.d :=
      mul_nonneg (le_of_lt (Params.eta_pos p hp)) (le_of_lt (Params.d_pos p hp))
    have h2 : 0 - p.theta ≤ 0 := by linarith [Params.theta_nonneg p hp]
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  simp only [State.advance, State.traceA, State.traceB, State.drive, State.delta,
    mul_zero, add_zero, zero_add]
  rw [clamp_eq_min_of_pos hwm hpos, clamp_eq_zero_of_nonpos hwm hnonpos]
  rfl

/-- Der Zustand nach der Reizfolge `[a]`. -/
theorem run_a (p : Params) (hp : p.Valid) :
    (system p).run [.a] = { xA := p.peak, xB := 0, wA := p.gap, wB := 0 } := by
  rw [system_run_eq, runList_singleton]
  exact advance_initial_a p hp

/-- Der Zustand nach der Reizfolge `[b]`. -/
theorem run_b (p : Params) (hp : p.Valid) :
    (system p).run [.b] = { xA := 0, xB := p.peak, wA := 0, wB := p.gap } := by
  rw [system_run_eq, runList_singleton]
  exact advance_initial_b p hp

/-- Der Zustand nach `[a]` erfüllt die Invariante. -/
theorem inv_after_a (p : Params) (hp : p.Valid) :
    ({ xA := p.peak, xB := 0, wA := p.gap, wB := 0 } : State).Inv p := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · linarith [Params.peak_pos p hp]
  · linarith [Params.peak_pos p hp]
  · linarith
  · linarith [Params.peak_pos p hp]
  · linarith [Params.gap_pos p hp]
  · exact Params.gap_le_wMax p hp
  · linarith
  · linarith [Params.wMax_pos p hp]

/-! ## Der Erhaltungstrade-off -/

/-- **Erhaltung setzt überlebende Spur voraus.**

Nach der zweiten Erfahrung ist der Lerndruck des Kanals A proportional zu
`rho · peak − theta`. Ist diese Größe negativ — die Spur der ersten Erfahrung
ist also verklungen — so wird die erste Assoziation *abgeschwächt*, und zwar
streng unterhalb der erworbenen Stärke.

Dies ist die erste Stelle, an der ein **Trade-off** formal auftritt: Erhaltung
und Neuverwerb konkurrieren um dieselbe Ressource (die präsynaptische Spur). -/
theorem run_ab_wA_lt {p : Params} (hp : p.Valid) (htrace : p.rho * p.peak < p.theta) :
    (system p).memory ((system p).run ([.a] ++ [.b])) 0 < p.gap := by
  have hwm : 0 ≤ p.wMax := le_of_lt (Params.wMax_pos p hp)
  have hdpos : 0 < p.rho * p.peak * p.gap + p.d := by
    have h1 : 0 ≤ p.rho * p.peak * p.gap :=
      mul_nonneg
        (mul_nonneg (le_of_lt (Params.rho_pos p hp)) (le_of_lt (Params.peak_pos p hp)))
        (le_of_lt (Params.gap_pos p hp))
    linarith [Params.d_pos p hp]
  have hdel : p.eta * (p.rho * p.peak * p.gap + p.d) * (p.rho * p.peak - p.theta) < 0 := by
    have h1 : 0 < p.eta := Params.eta_pos p hp
    have h3 : p.rho * p.peak - p.theta < 0 := by linarith
    exact mul_neg_of_pos_of_neg (mul_pos h1 hdpos) h3
  rw [System.run_append, System.runFrom_cons, System.runFrom_nil, run_a p hp]
  simp only [State.advance, State.delta, State.traceA, State.traceB, State.drive,
    mul_zero, add_zero, zero_add]
  exact clamp_lt_self (Params.gap_le_wMax p hp) hdel (Params.gap_pos p hp)

/-- **Erhaltung unter überlebender Spur.**

Ist die Spur der ersten Erfahrung beim Reiz `b` noch stärker als die
Depressionsschwelle, so wird die erste Assoziation *nicht* geschwächt. -/
theorem run_ab_wA_ge {p : Params} (hp : p.Valid) (htrace : p.rho * p.peak ≥ p.theta) :
    (system p).memory ((system p).run ([.a] ++ [.b])) 0 ≥ p.gap := by
  have hwm : 0 ≤ p.wMax := le_of_lt (Params.wMax_pos p hp)
  have hdpos : 0 < p.rho * p.peak * p.gap + p.d := by
    have h1 : 0 ≤ p.rho * p.peak * p.gap :=
      mul_nonneg
        (mul_nonneg (le_of_lt (Params.rho_pos p hp)) (le_of_lt (Params.peak_pos p hp)))
        (le_of_lt (Params.gap_pos p hp))
    linarith [Params.d_pos p hp]
  have hdel : 0 ≤ p.eta * (p.rho * p.peak * p.gap + p.d) * (p.rho * p.peak - p.theta) := by
    have h1 : 0 ≤ p.eta := le_of_lt (Params.eta_pos p hp)
    have h3 : 0 ≤ p.rho * p.peak - p.theta := by linarith
    exact mul_nonneg (mul_nonneg h1 (le_of_lt hdpos)) h3
  rw [System.run_append, System.runFrom_cons, System.runFrom_nil, run_a p hp]
  simp only [State.advance, State.delta, State.traceA, State.traceB, State.drive,
    mul_zero, add_zero, zero_add]
  exact clamp_ge_self (le_of_lt (Params.gap_pos p hp)) (Params.gap_le_wMax p hp) hdel

/-! ## Die Lokalität -/

/-- **Die Lernregel ist lokal.**

Es gibt *eine* Funktion `tamRule`, die für alle Kanäle gilt: sie liest die
präsynaptische Aktivität des Kanals, die postsynaptische Aktivität und das
eigene Gewicht. Kanäle außerhalb von `A` und `B` werden nicht besondert
behandelt — ihre Aktualisierung ist identisch null.

Damit ist formal ausgeschlossen, dass

* ein Kanal eine Sonderbehandlung erfährt (keine aufgabenspezifisch vorgegebenen
  Gedächtnisverbindungen),
* globale Größen oder Labels in den Lernpfad gelangen (der Rahmen bietet
  dafür keinen Platz). -/
theorem tam_locality (p : Params) (hwm : 0 ≤ p.wMax) :
    Locality (system p) (tamPre p) (tamPost p) (tamRule p) := by
  intro st o k
  cases k with
  | zero =>
      simp only [tamPre, tamPost, tamRule]
      rfl
  | succ k =>
      cases k with
      | zero =>
          simp only [tamPre, tamPost, tamRule]
          rfl
      | succ k =>
          have hz : (0 : ℝ) ≤ p.wMax := hwm
          simp only [tamPre, tamPost, tamRule, sub_self, sub_zero, zero_add, mul_zero]
          unfold clamp
          rw [min_eq_right hz, max_eq_left (le_refl 0)]

/-! ## Die Meilenstein-Eigenschaften -/

/-- **Die Schranken des Gedächtnisses.** -/
theorem mem_le {p : Params} {st : State} (h : st.Inv p) (k : Channel) :
    |(system p).memory st k| ≤ p.wMax := by
  have h0 : 0 ≤ st.wA := h.2.1
  have h1 : st.wA ≤ p.wMax := h.2.2.1
  have h2 : 0 ≤ st.wB := h.2.2.2.1
  have h3 : st.wB ≤ p.wMax := h.2.2.2.2
  have h4 : 0 ≤ p.wMax := le_trans h0 h1
  rcases k with _ | k
  · have hm : (system p).memory st 0 = st.wA := rfl
    rw [hm, abs_of_nonneg h0]
    exact h1
  rcases k with _ | k
  · have hm : (system p).memory st 1 = st.wB := rfl
    rw [hm, abs_of_nonneg h2]
    exact h3
  · have hm : (system p).memory st (k + 2) = 0 := rfl
    rw [hm, abs_of_nonneg (le_refl 0)]
    exact h4

/-- **Die Schranke der abgegebenen Größe.** -/
theorem readout_le {p : Params} {st : State} (h : st.Inv p) :
    |(system p).readout st| ≤ 2 * p.wMax := by
  have h0 : 0 ≤ st.wA := h.2.1
  have h1 : st.wA ≤ p.wMax := h.2.2.1
  have h2 : 0 ≤ st.wB := h.2.2.2.1
  have h3 : st.wB ≤ p.wMax := h.2.2.2.2
  have hr : (system p).readout st = st.wA + st.wB := by simp
  rw [hr, abs_of_nonneg (by linarith)]
  linarith

/-- **Die Schranke der Antwort.** -/
theorem respond_le {p : Params} {st : State} (h : st.Inv p) (o : Obs) :
    |(system p).respond st o| ≤ 2 * p.wMax := by
  have h0 : 0 ≤ st.wA := h.2.1
  have h1 : st.wA ≤ p.wMax := h.2.2.1
  have h2 : 0 ≤ st.wB := h.2.2.2.1
  have h3 : st.wB ≤ p.wMax := h.2.2.2.2
  have h4 : 0 ≤ p.wMax := le_trans h0 h1
  cases o with
  | idle =>
      have hr : (system p).respond st .idle = 0 := by simp
      rw [hr, abs_of_nonneg (le_refl 0)]
      linarith
  | a =>
      have hr : (system p).respond st .a = st.wA := by simp
      rw [hr, abs_of_nonneg h0]
      linarith
  | b =>
      have hr : (system p).respond st .b = st.wB := by simp
      rw [hr, abs_of_nonneg h2]
      linarith
  | both =>
      have hr : (system p).respond st .both = st.wA + st.wB := by simp
      rw [hr, abs_of_nonneg (by linarith)]
      linarith

/-- **Der erste Meilenstein.**

Es existieren Parameter, für die ein lokal lernendes System zwei unabhängige
Assoziationen nacheinander erwerben und anschließend gemeinsam abrufen kann:
erwerben (`Acquisition`), erhalten (`Retention`), trennen (`Selectivity`),
beschränkt bleiben (`Stability`) und dabei ausschließlich lokal lernen
(`Locality`).

Die einzige zusätzliche Annahme ist `rho · peak ≥ theta`: die präsynaptische
Spur der ersten Erfahrung muss die Depressionsschwelle noch überleben, wenn
die zweite Erfahrung verarbeitet wird. -/
theorem milestone_two_association {p : Params} (hp : p.Valid)
    (htrace : p.rho * p.peak ≥ p.theta) :
    ∃ (gap : ℝ),
      0 < gap ∧
      Acquisition (system p) [.a] .a 0 gap ∧
      Acquisition (system p) [.b] .b 1 gap ∧
      Retention (system p) [.a] [.b] 0 0 ∧
      Selectivity (system p) [.a] [.b] .a .b 0 1 gap ∧
      Stability (system p) (2 * p.wMax) ∧
      Locality (system p) (tamPre p) (tamPost p) (tamRule p) := by
  have hmemA : (system p).memory ((system p).run [.a]) 0 = p.gap := by
    rw [run_a p hp]
  have hmemAinit : (system p).memory (system p).initial 0 = 0 := by simp
  have hmemB : (system p).memory ((system p).run [.b]) 1 = p.gap := by
    rw [run_b p hp]
  have hmemBinit : (system p).memory (system p).initial 1 = 0 := by simp
  have hmemA1 : (system p).memory ((system p).run [.a]) 1 = 0 := by
    rw [run_a p hp]
  have hmemB0 : (system p).memory ((system p).run [.b]) 0 = 0 := by
    rw [run_b p hp]
  have hrespA : (system p).respond ((system p).run [.a]) .a = p.gap := by
    rw [run_a p hp]
  have hrespAinit : (system p).respond (system p).initial .a = 0 := by simp
  have hrespB : (system p).respond ((system p).run [.b]) .b = p.gap := by
    rw [run_b p hp]
  have hrespBinit : (system p).respond (system p).initial .b = 0 := by simp
  have hrespAb : (system p).respond ((system p).run [.a]) .b = 0 := by
    rw [run_a p hp]
  have hsep : (system p).Separates .a .b p.gap := by
    refine ⟨(system p).run [.a], System.reachable_run (system p) [.a], ?_⟩
    rw [hrespA, hrespAb, sub_zero, abs_of_nonneg (le_of_lt (Params.gap_pos p hp))]
  have hstab : Stability (system p) (2 * p.wMax) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [Params.wMax_pos p hp]
    · intro st hr
      exact readout_le (inv_reachable hp hr)
    · intro st hr k
      exact (mem_le (inv_reachable hp hr) k).trans (by linarith [Params.wMax_pos p hp])
    · intro st hr o
      exact respond_le (inv_reachable hp hr) o
  refine ⟨p.gap, Params.gap_pos p hp, ?_, ?_, ?_, ?_, hstab, ?_⟩
  · refine ⟨Params.gap_pos p hp, ?_, ?_⟩
    · rw [hmemA, hmemAinit, sub_zero, abs_of_nonneg (le_of_lt (Params.gap_pos p hp))]
    · rw [hrespA, hrespAinit, sub_zero, abs_of_nonneg (le_of_lt (Params.gap_pos p hp))]
  · refine ⟨Params.gap_pos p hp, ?_, ?_⟩
    · rw [hmemB, hmemBinit, sub_zero, abs_of_nonneg (le_of_lt (Params.gap_pos p hp))]
    · rw [hrespB, hrespBinit, sub_zero, abs_of_nonneg (le_of_lt (Params.gap_pos p hp))]
  · refine ⟨le_refl 0, ?_⟩
    rw [hmemA]
    norm_num
    exact run_ab_wA_ge hp htrace
  · refine ⟨Params.gap_pos p hp, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmemA, hmemAinit, sub_zero, abs_of_nonneg (le_of_lt (Params.gap_pos p hp))]
    · rw [hmemB, hmemBinit, sub_zero, abs_of_nonneg (le_of_lt (Params.gap_pos p hp))]
    · rw [hmemA1, hmemBinit]
    · rw [hmemB0, hmemAinit]
    · exact hsep
  · exact tam_locality p (le_of_lt (Params.wMax_pos p hp))

/-- **Der Meilenstein mit den konkreten Parametern des Modells.**

Für `milestoneParams` gilt `rho · peak = theta` — die Spur überlebt die
Schwelle genau. Damit ist der erste Meilenstein für ein *einziges*,
vollständig angegebenes Parameterset erfüllt. -/
theorem milestone_concrete : ∃ (gap : ℝ),
    0 < gap ∧
    Acquisition (system milestoneParams) [.a] .a 0 gap ∧
    Acquisition (system milestoneParams) [.b] .b 1 gap ∧
    Retention (system milestoneParams) [.a] [.b] 0 0 ∧
    Selectivity (system milestoneParams) [.a] [.b] .a .b 0 1 gap ∧
    Stability (system milestoneParams) (2 * milestoneParams.wMax) ∧
    Locality (system milestoneParams) (tamPre milestoneParams)
      (tamPost milestoneParams) (tamRule milestoneParams) := by
  have hp : milestoneParams.Valid := by
    norm_num [milestoneParams, Params.Valid]
  have htrace : milestoneParams.rho * milestoneParams.peak ≥ milestoneParams.theta := by
    norm_num [milestoneParams]
  exact milestone_two_association hp htrace

end
end Tam
end Research
