import NERVA.Dynamics.Membrane

/-!
H138 und H139. Ein Motor erhält die Summe seiner Kernankünfte mit
Gewicht 3/320 und gegebenenfalls einen zusätzlichen Impuls von 13/20.
Der frühere Kernkontakt hatte Gewicht 3/160. Die Zelle hat konstanten
intrinsischen Strom, keine Adaptation oder Modulation, Ruhe und Reset
bei null, Schwelle eins, 20 ms Zeitkonstante und 5 ms Refraktärzeit.
Die gesamte Ankunft pro 10 ms wird einmal integriert.

Wir verwenden das reelle NERVA-Modell. Die Sätze über eine Zelle
machen keine Vorhersage über die Wahl zwischen 29 Motoren, die Zahl
der gemessenen Ankünfte oder die Rundung der f32-Rechnung.
-/
namespace Research.MotorDrive
open NERVA
noncomputable section

def motor : LifParams := ⟨0, 1, 0, 20000, 5000, by norm_num, by norm_num, by norm_num⟩

def q : ℝ := Real.exp (-(1/2))

theorem abklingen : 0.6065 < q ∧ q < 0.6066 := by
  have pos : 0 < q := Real.exp_pos _
  have square : q * q = Real.exp (-1) := by
    rw [q, ← Real.exp_add]
    norm_num
  have a := Real.exp_neg_one_gt_d9
  have b := Real.exp_neg_one_lt_d9
  rw [← square] at a b
  constructor <;> nlinarith

theorem entwicklung (v i : ℝ) :
    lifAdvance motor i v 10000 = q * v + (1-q) * (i/50) := by
  norm_num [lifAdvance, decayTowards, lifEquilibrium, decayFactor, motor, q]
  ring

/-- Während einer Eingabepause darf der konstante Strom in einzelnen
Takten oder zusammen für die ganze Dauer fortgeschrieben werden. -/
theorem pause (v i : ℝ) (dt : ℕ) :
    lifAdvance motor i (lifAdvance motor i v dt) 10000 = lifAdvance motor i v (dt+10000) :=
  lifAdvance_split _ _ _ _ _

theorem bereit (s : NeuronState) (t : SimTime) :
    ¬isRefractory (applySpike motor s t) (t + 10000) := by
  simp [isRefractory, applySpike, motor]

def eingang (n : ℕ) (zusatz : Bool) : ℝ :=
  n * (3/320) + if zusatz then 13/20 else 0

def trifft (v i : ℝ) (n : ℕ) (b : Bool) : Prop :=
  willFire motor { NeuronState.rest motor with potential := lifAdvance motor i v 10000 }
    10000 (eingang n b)

theorem schwelle (v i : ℝ) (n : ℕ) (b : Bool) :
    trifft v i n b ↔ 1 ≤ q * v + (1-q) * (i/50) + eingang n b := by
  rw [← entwicklung]
  simp [trifft, willFire, effectiveThreshold, isRefractory, NeuronState.rest, motor]

/-- Exaktes Kriterium für alle Startspannungen unterhalb der Schwelle.
Die Gleichheit am Rand reicht zur Stille, da der Start strikt unter 1 liegt. -/
theorem sicher_ruhig (i : ℝ) (n : ℕ) :
    (∀ v < 1, ¬trifft v i n false) ↔ (n : ℝ) * (3/320) ≤ (1-q) * (1-i/50) := by
  obtain ⟨lo, hi⟩ := abklingen
  simp only [schwelle, eingang, Bool.false_eq_true, ite_false, add_zero, not_le]
  constructor
  · intro alle
    by_contra! h
    let d := (n : ℝ) * (3/320) - (1-q) * (1-i/50)
    have hd : 0 < d := sub_pos.mpr h
    have test := alle (1-d) (by linarith)
    have rest := mul_pos (show 0 < 1-q by linarith) hd
    unfold d at test rest
    linarith
  · intro klein v hv
    have := mul_lt_mul_of_pos_left hv (show 0 < q by linarith)
    linarith

/-- Die Grenzen 33 und 20 sind als gleichmäßige Garantien scharf. -/
theorem grenzen (n : ℕ) :
    ((∀ i ≤ (10 : ℝ), ∀ v < 1, ¬trifft v i n false) ↔ n ≤ 33) ∧
    ((∀ i ≤ (25 : ℝ), ∀ v < 1, ¬trifft v i n false) ↔ n ≤ 20) := by
  obtain ⟨lo, hi⟩ := abklingen
  simp only [sicher_ruhig]
  constructor
  · constructor
    · intro h
      by_contra! hn
      have count : (34 : ℝ) ≤ n := by exact_mod_cast (show 34 ≤ n by omega)
      linarith [h 10 le_rfl]
    · intro hn i cap
      have count : (n : ℝ) ≤ 33 := by exact_mod_cast hn
      linarith [mul_nonneg (show 0 ≤ 1-q by linarith) (sub_nonneg.mpr cap)]
  · constructor
    · intro h
      by_contra! hn
      have count : (21 : ℝ) ≤ n := by exact_mod_cast (show 21 ≤ n by omega)
      linarith [h 25 le_rfl]
    · intro hn i cap
      have count : (n : ℝ) ≤ 20 := by exact_mod_cast hn
      linarith [mul_nonneg (show 0 ≤ 1-q by linarith) (sub_nonneg.mpr cap)]

/-- Dieselben 32 Ankünfte aus derselben Spannung. Eine stärkere Salve
mit 107 Ankünften reicht sogar aus Ruhe beim halbierten Gewicht. -/
theorem unterschied :
    willFire motor { NeuronState.rest motor with potential := lifAdvance motor 0 (4/5) 10000 }
      10000 (32 * (3/160)) ∧ ¬trifft (4/5) 0 32 false ∧ trifft 0 0 107 false := by
  rw [entwicklung]
  simp [willFire, effectiveThreshold, isRefractory, NeuronState.rest, motor,
    schwelle, eingang]
  obtain ⟨lo, hi⟩ := abklingen
  norm_num
  constructor <;> linarith

/-- Zeitindex null bezeichnet den Zustand vor dem ersten Takt.
N zählt die Kernankünfte, B den verzögerten Zusatzimpuls. -/
structure Verlauf where
  start : ℝ
  strom : ℝ
  N : ℕ → ℕ
  B : ℕ → Bool

open Classical in
def v (s : Verlauf) : ℕ → ℝ
  | 0 => s.start
  | t+1 => if trifft (v s t) s.strom (s.N t) (s.B t) then 0 else
      lifAdvance motor s.strom (v s t) 10000 + eingang (s.N t) (s.B t)

def impuls (s : Verlauf) (t : ℕ) := trifft (v s t) s.strom (s.N t) (s.B t)

theorem ohne (s : Verlauf) (t : ℕ) (h : ¬impuls s t) :
    v s (t+1) = q * v s t + (1-q) * (s.strom/50) + eingang (s.N t) (s.B t) := by
  unfold impuls at h
  rw [v, ite_eq_right h, entwicklung]

theorem unter_schwelle (s : Verlauf) (start : s.start < 1) (t : ℕ) : v s t < 1 := by
  cases t with
  | zero => exact start
  | succ t =>
    by_cases h : impuls s t
    · unfold impuls at h
      rw [v, ite_eq_left h]
      norm_num
    · rw [ohne s t h]
      exact lt_of_not_ge ((schwelle _ _ _ _).not.mp h)

theorem stille (s : Verlauf) (start : s.start < 1) (t : ℕ)
    (frei : s.B t = false)
    (klein : (s.strom ≤ 10 ∧ s.N t ≤ 33) ∨ (s.strom ≤ 25 ∧ s.N t ≤ 20)) :
    ¬impuls s t := by
  rw [impuls, frei]
  rcases klein with ⟨i, n⟩ | ⟨i, n⟩
  · exact (grenzen _).1.mpr n _ i _ (unter_schwelle s start t)
  · exact (grenzen _).2.mpr n _ i _ (unter_schwelle s start t)

private theorem basis (s : Verlauf) (a : ℝ) (ha : a ≤ 0) (hs : a ≤ s.start)
    (hi : a ≤ s.strom/50) (t : ℕ) : a ≤ v s t := by
  induction t with
  | zero => exact hs
  | succ t ih =>
    by_cases h : impuls s t
    · unfold impuls at h
      rw [v, ite_eq_left h]
      exact ha
    · rw [ohne s t h]
      obtain ⟨lo, up⟩ := abklingen
      have pos : 0 ≤ eingang (s.N t) (s.B t) := by
        unfold eingang
        split <;> positivity
      linarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ q by linarith),
                mul_le_mul_of_nonneg_left hi (show 0 ≤ 1-q by linarith)]

/-- Untere Schranke für den Spannungsgewinn über der Basis bis zum ersten Impuls. -/
def gewinn : ℕ → ℝ
  | 0 => 0
  | n+1 => 0.6065 * gewinn n + 13/20

theorem block (s : Verlauf) (a : ℝ) (ha : a ≤ 0) (hs : a ≤ s.start)
    (hi : a ≤ s.strom/50) (start : s.start < 1)
    (t n : ℕ) (serie : ∀ k < n, s.B (t+k) = true) (genug : 1 ≤ a + gewinn n) :
    ∃ k < n, impuls s (t+k) := by
  by_contra! still
  have bound : a + gewinn n ≤ v s (t+n) := by
    have ind (j : ℕ) (hj : j ≤ n) : a + gewinn j ≤ v s (t+j) := by
      induction j with
      | zero => simpa [gewinn] using basis s a ha hs hi t
      | succ j ih =>
        rw [← Nat.add_assoc, ohne s _ (still j hj), serie j hj, gewinn]
        obtain ⟨lo, up⟩ := abklingen
        have gap := sub_nonneg.mpr (basis s a ha hs hi (t+j))
        have extra := mul_nonneg (sub_nonneg.mpr lo.le) gap
        have core : 0 ≤ (s.N (t+j) : ℝ) * (3/320) := by positivity
        simp only [eingang, ↓reduceIte]
        linarith [ih (by omega), mul_le_mul_of_nonneg_left hi (show 0 ≤ 1-q by linarith)]
    exact ind n le_rfl
  exact (unter_schwelle s start (t+n)).not_ge (genug.trans bound)

/-- Für alle erlaubten Ströme ab −25 genügen fünf von acht Impulsen. -/
theorem acht (s : Verlauf) (t : ℕ) (serie : ∀ k < 8, s.B (t+k) = true)
    (start : -1/2 ≤ s.start ∧ s.start < 1) (strom : -25 ≤ s.strom) :
    ∃ k < 5, impuls s (t+k) :=
  block s (-1/2) (by norm_num) start.1 (by linarith) start.2 t 5
    (fun k hk => serie k (by omega)) (by norm_num [gewinn])

/-- Bei Strom ab −14 trifft jeder vollständige Dreierblock, bei Strom
ab −2 jedes Paar. Für die acht aufeinanderfolgenden Zusatzimpulse sind
das mindestens zwei bzw. vier Impulse der einzelnen Motorzelle. -/
theorem teilbloecke (s : Verlauf) (t : ℕ) (serie : ∀ k < 8, s.B (t+k) = true)
    (start : 0 ≤ s.start ∧ s.start < 1) :
    (-14 ≤ s.strom → ∀ j < 2, ∃ k < 3, impuls s (t+3*j+k)) ∧
    (-2 ≤ s.strom → ∀ j < 4, ∃ k < 2, impuls s (t+2*j+k)) := by
  constructor
  · intro strom j hj
    apply block s (-14/50) (by norm_num) (by linarith [start.1]) (by linarith) start.2
    · intro k hk
      rw [Nat.add_assoc]
      exact serie _ (by omega)
    · norm_num [gewinn]
  · intro strom j hj
    apply block s (-2/50) (by norm_num) (by linarith [start.1]) (by linarith) start.2
    · intro k hk
      rw [Nat.add_assoc]
      exact serie _ (by omega)
    · norm_num [gewinn]

/-- Bei erlaubtem Strom und bis dahin unterschwelliger Spannung
gibt es auch innerhalb eines leeren Intervalls keinen Schwellenübertritt. -/
theorem zwischen (s : Verlauf) (start : s.start < 1) (cap : s.strom ≤ 25)
    (t dt : ℕ) : lifAdvance motor s.strom (v s t) dt < 1 := by
  apply lt_of_le_of_lt (lifAdvance_between _ _ _ _).2
  apply max_lt _ (unter_schwelle s start t)
  norm_num [lifEquilibrium, motor]
  linarith

open Classical in
def anzahl (s : Verlauf) : ℕ := ((Finset.range 32).filter (impuls s)).card

/-- Bedingte Folgerung für das ganze Motorfenster. Nur ein Port erhält
Zusatzimpulse bei den Teilindizes 1 bis 8. Alle anderen bleiben in der
ruhigen Zone. Dann ist der betreffende Port bereits nach Impulszahl
eindeutig vorn, unabhängig von beiden weiteren Vergleichskriterien. -/
theorem allein (s : Fin 29 → Verlauf) (p : Fin 29)
    (start : ∀ j, 0 ≤ (s j).start ∧ (s j).start < 1)
    (relais : ∀ k < 8, (s p).B (1+k) = true) (strom : -25 ≤ (s p).strom)
    (andere : ∀ j, j ≠ p → (s j).strom ≤ 10 ∧
      ∀ t < 32, (s j).B t = false ∧ (s j).N t ≤ 33) :
    0 < anzahl (s p) ∧ ∀ j, j ≠ p → anzahl (s j) = 0 := by
  classical
  constructor
  · obtain ⟨k, hk, fire⟩ := acht (s p) 1 relais
      ⟨by linarith [(start p).1], (start p).2⟩ strom
    exact Finset.card_pos.mpr ⟨1+k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), fire⟩⟩
  · intro j hj
    obtain ⟨hi, h⟩ := andere j hj
    rw [anzahl, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨mem, fire⟩ := Finset.mem_filter.mp ht
    obtain ⟨frei, klein⟩ := h t (Finset.mem_range.mp mem)
    exact stille _ (start j).2 _ frei (.inl ⟨hi, klein⟩) fire

end
end Research.MotorDrive
