/-
# NERVA — Grundlagen (Zeit, Polarität, Gewichtsmagnitude, Konfigurationsaxiome)

Diese Datei formalisiert die tragenden Typen und Invarianten der NERVA-Regeln:

* `SimTime` — Simulationszeit in ganzen Mikrosekunden (Grundregel 1: kein globaler Tick).
* `Polarity` — Vorzeichen der Wirkung wird allein durch die Polarität der sendenden Zelle
  festgelegt (Grundregel 8).
* `Weight` — **nichtnegative Magnitude**; ein Lernschritt kann das Vorzeichen nie umdrehen.
* `WeightBounds` — inklusives Intervall für Gewichtsmagnitudes.
* `LearningConfigAxioms`, `NeuronConfigAxioms` — die Axiome der Konfigurationsvalidierung
  aus `src/config/`.

Alle Fließkommazahlen werden auf `ℝ` abgebildet. Die Rust-Implementierung rechnet in `f32`;
die Verifikation liegt damit auf der exakten reellen Ebene (siehe `README.md`, Abschnitt
"Abstraktion").
-/
import Mathlib

namespace NERVA

/-! ## Simulationszeit -/

/-- Simulationszeit in ganzen Mikrosekunden. `SimTime` ist eine totale Ordnung; es gibt
keinen globalen Tick, nur Zeitstempel auf Ereignissen (Grundregel 1). -/
abbrev SimTime := Nat

/-- Abgelaufene Mikrosekunden zwischen zwei Zeitstempeln, `none` wenn die Zeit rückwärts
läuft. Entspricht `SimTime::duration_since` in `src/primitives/time.rs`. -/
def elapsedSince (later earlier : SimTime) : Option Nat :=
  if earlier ≤ later then some (later - earlier) else none

/-- Abgelaufene Mikrosekunden, gesättigt bei `0` wenn die Zeit rückwärts läuft. -/
def elapsedClamped (later earlier : SimTime) : Nat := later - earlier

@[simp] theorem elapsedClamped_of_le {later earlier : SimTime} (h : earlier ≤ later) :
    elapsedClamped later earlier = later - earlier := by
  simp [elapsedClamped]

@[simp] theorem elapsedSince_of_le {later earlier : SimTime} (h : earlier ≤ later) :
    elapsedSince later earlier = some (later - earlier) := by
  simp [elapsedSince, h]

theorem elapsedSince_of_lt {later earlier : SimTime} (h : earlier < later) :
    elapsedSince later earlier = some (later - earlier) := by
  simp [elapsedSince, Nat.le_of_lt h]

theorem elapsedSince_none_iff {later earlier : SimTime} :
    elapsedSince later earlier = none ↔ later < earlier := by
  by_cases h : earlier ≤ later
  · simp [elapsedSince, h, Nat.not_lt.mpr h]
  · have h' : later < earlier := Nat.lt_of_not_ge h
    simp [elapsedSince, h, h']

/-- Zeit läuft monoton: `a ≤ b` impliziert `a + c ≤ b + c`. -/
theorem SimTime.add_le_add_right {a b : SimTime} (h : a ≤ b) (c : SimTime) : a + c ≤ b + c :=
  Nat.add_le_add_right h c

/-- Drei Zeitpunkte `a ≤ b ≤ c` spannen eine nichtnegative Dauer. -/
theorem SimTime.durations_nonneg {a b c : SimTime} (hab : a ≤ b) (hbc : b ≤ c) :
    elapsedClamped c b ≤ elapsedClamped c a :=
  Nat.sub_le_sub_left hab c

/-! ## Polarität -/

/-- Wirkungsrichtung einer Zelle. Das Vorzeichen der Transmission wird **allein** hier
festgelegt; ein Lernschritt darf es nicht umdrehen (Grundregel 8). -/
inductive Polarity
  | excitatory
  | inhibitory
  deriving DecidableEq, Repr

/-- Numerisches Vorzeichen der Polarität. -/
def Polarity.sign : Polarity → ℝ
  | .excitatory => 1
  | .inhibitory => -1

@[simp] theorem Polarity.sign_excitatory : Polarity.excitatory.sign = 1 := rfl
@[simp] theorem Polarity.sign_inhibitory : Polarity.inhibitory.sign = -1 := rfl

/-- Das Vorzeichen ist Deterministisch und wird nicht vom Lernen verändert. -/
theorem Polarity.sign_ne_zero (p : Polarity) : p.sign ≠ 0 := by
  cases p <;> simp

/-- Exzitatorisch und inhibitorisch haben entgegengesetzte Vorzeichen. -/
theorem Polarity.sign_inhibitory_neg_excitatory :
    Polarity.inhibitory.sign = -Polarity.excitatory.sign := rfl

/-! ## Gewichtsmagnitude -/

/-- Ein synaptisches Gewicht ist eine **nichtnegative Magnitude**. Das Vorzeichen der
Wirkung steckt in `Polarity`, nicht im Gewicht (`src/primitives/weight.rs`). -/
structure Weight where
  /-- Die Magnitude selbst. -/
  value : ℝ
  /-- Invariante: eine Weight ist nie negativ. -/
  nonneg : 0 ≤ value

namespace Weight

/-- Die Null-Magnitude. -/
def zero : Weight := ⟨0, le_rfl⟩

/-- Konstruktion aus einem beliebigen nichtnegativen Wert. -/
def ofNonneg (v : ℝ) (h : 0 ≤ v) : Weight := ⟨v, h⟩

@[simp] theorem value_zero : zero.value = 0 := rfl

/-- `Weight` ist nichtnegativ (die zentrale Magnitude-Invariante). -/
theorem magnitude_nonneg (w : Weight) : 0 ≤ w.value := w.nonneg

end Weight

/-- Inklusives Intervall für nichtnegative Gewichtsmagnitudes. Entspricht `WeightBounds`
in `src/learning/bounds.rs`. -/
structure WeightBounds where
  /-- Untere Schranke. -/
  min : ℝ
  /-- Obere Schranke. -/
  max : ℝ
  /-- Untere Schranke ist nichtnegativ. -/
  min_nonneg : 0 ≤ min
  /-- Untere Schranke liegt nicht über der oberen. -/
  min_le_max : min ≤ max

namespace WeightBounds

/-- Standard-Intervall der Konfiguration (`src/config/learning.rs`). -/
def standard : WeightBounds := ⟨0, 1, by norm_num, by norm_num⟩

/-- Wettbewerbs-Intervall (`src/learning/competition.rs`): `0 ≤ w ≤ 2`. -/
def competition : WeightBounds := ⟨0, 2, by norm_num, by norm_num⟩

/-- Beschneidet eine Magnitude auf das Intervall (Rust: `f32::clamp`). -/
def clamp (b : WeightBounds) (w : ℝ) : ℝ := Max.max b.min (Min.min b.max w)

/-- Die Beschneidung landet stets im Intervall. -/
theorem clamp_mem (b : WeightBounds) (w : ℝ) : b.min ≤ b.clamp w ∧ b.clamp w ≤ b.max := by
  constructor
  · exact le_max_left _ _
  · exact max_le b.min_le_max (min_le_left b.max w)

/-- Beschneidung ist monoton. -/
theorem clamp_mono (b : WeightBounds) {w₁ w₂ : ℝ} (h : w₁ ≤ w₂) : b.clamp w₁ ≤ b.clamp w₂ :=
  max_le_max le_rfl (min_le_min le_rfl h)

/-- Beschneidung ist idempotent. -/
theorem clamp_idem (b : WeightBounds) (w : ℝ) : b.clamp (b.clamp w) = b.clamp w := by
  have h1 : Min.min b.max (b.clamp w) = b.clamp w := min_eq_right (clamp_mem b w).2
  have h2 : Max.max b.min (b.clamp w) = b.clamp w := max_eq_right (clamp_mem b w).1
  change Max.max b.min (Min.min b.max (b.clamp w)) = b.clamp w
  rw [h1, h2]

end WeightBounds

/-! ## Konfigurationsaxiome -/

/-- Positivitätsaxiom: `τ > 0` (Membranzeitkonstante, STDP-Zeitkonstanten, ...). -/
def PositiveTimeConstant (τ : ℝ) : Prop := 0 < τ

/-- Wahrscheinlichkeitsaxiom: `p ∈ [0,1]`. -/
def Probability (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1

/-- Die Lernregel-Axiome aus `src/config/learning.rs`:
`A₊, A₋ ≥ 0`, `τ₊, τ₋ > 0`, Fenster ≠ 0, `0 ≤ min ≤ max`. -/
structure LearningConfigAxioms where
  /-- Potentiation Amplitude. -/
  aPlus : ℝ
  /-- Depression Amplitude. -/
  aMinus : ℝ
  /-- Zeitkonstante Potentiation. -/
  tauPlus : ℝ
  /-- Zeitkonstante Depression. -/
  tauMinus : ℝ
  /-- STDP-Fenster in Mikrosekunden. -/
  windowUs : ℕ
  /-- Gewichtsobergrenze. -/
  maxWeight : ℝ
  /-- Gewichtsuntergrenze. -/
  minWeight : ℝ
  /-- `A₊ ≥ 0`. -/
  aPlus_nonneg : 0 ≤ aPlus
  /-- `A₋ ≥ 0`. -/
  aMinus_nonneg : 0 ≤ aMinus
  /-- `τ₊ > 0`. -/
  tauPlus_pos : 0 < tauPlus
  /-- `τ₋ > 0`. -/
  tauMinus_pos : 0 < tauMinus
  /-- Fenster ist nicht leer. -/
  windowUs_pos : 0 < windowUs
  /-- `min ≤ max`. -/
  min_le_max : minWeight ≤ maxWeight
  /-- `min ≥ 0`. -/
  minWeight_nonneg : 0 ≤ minWeight

/-- Die Neuronen-Axiome aus `src/config/runtime.rs`: `θ > V_rest`, `V_reset < θ`,
`τ_m > 0`, `τ_A > 0`. -/
structure NeuronConfigAxioms where
  /-- Ruhepotential. -/
  resting : ℝ
  /-- Resetpotential. -/
  reset : ℝ
  /-- Schwelle. -/
  threshold : ℝ
  /-- Membranzeitkonstante. -/
  tauM : ℝ
  /-- Spurenzeitkonstante. -/
  tauA : ℝ
  /-- Schwelle liegt über dem Ruhepotential. -/
  threshold_gt_resting : resting < threshold
  /-- Resetpotential liegt unter der Schwelle. -/
  reset_lt_threshold : reset < threshold
  /-- `τ_m > 0`. -/
  tauM_pos : 0 < tauM
  /-- `τ_A > 0`. -/
  tauA_pos : 0 < tauA

end NERVA
