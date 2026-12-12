import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! H129. Gemeinsame Abschwächung der Raten aller ON- und OFF-Kanäle
vor der Kappung bei 120 Hz. Exakte reelle Arithmetik. Die Aussagen zur
Trennbarkeit gelten vor der Erzeugung und Zählung der Impulse. -/
namespace Research.ExposureCap
noncomputable section

def rate (k r : ℝ) := min 120 (r/k)

variable {C : Type} {k l r s : ℝ}

def muster (k : ℝ) (x : C → ℝ) := fun c => rate k (x c)

/-- In ursprünglichen Einheiten liegt die Kappungsgrenze bei 120 k. -/
theorem grenze (hk : 0 < k) (r : ℝ) :
    k * rate k r = min (120*k) r := by
  unfold rate
  rw [mul_min_of_nonneg _ _ hk.le, mul_div_cancel₀ _ hk.ne', mul_comm k 120]

theorem gleich (hk : 0 < k) :
    rate k r = rate k s ↔ r = s ∨ 120*k ≤ min r s := by
  rw [← mul_right_inj' hk.ne', grenze hk, grenze hk, le_min_iff]
  simp only [min_def]
  split_ifs <;> grind

/-- Liegt der kleinere von zwei verschiedenen Werten genau auf der
Grenze, bleiben sie gebunden. Erst eine strikte Ungleichung trennt sie. -/
theorem getrennt (hk : 0 < k) :
    rate k r ≠ rate k s ↔ r ≠ s ∧ min r s < 120*k := by
  simp only [ne_eq, gleich hk, not_or, not_le]

theorem unterscheidbar (hk : 0 < k) (x y : C → ℝ) :
    muster k x ≠ muster k y ↔ ∃ c, x c ≠ y c ∧ min (x c) (y c) < 120*k := by
  simp only [muster, ne_eq, funext_iff, not_forall, ← getrennt hk]

/-- Jede Gleichheitsklasse bei l liegt in einer Klasse bei k. -/
theorem verfeinerung (hk : 0 < k) (ordnung : k ≤ l) (x y : C → ℝ)
    (gleichheit : muster l x = muster l y) : muster k x = muster k y := by
  funext c
  apply (gleich hk).mpr
  rcases (gleich (hk.trans_le ordnung)).mp (congrFun gleichheit c) with eq | beide
  · exact Or.inl eq
  · exact Or.inr (le_trans (by linarith : 120*k ≤ 120*l) beide)

/-- Für ein bisher ununterscheidbares Paar ist dies die genaue
Bedingung für eine Aufspaltung beim Wechsel von k zu l. -/
theorem aufspaltung (hk : 0 < k) (hl : 0 < l) (x y : C → ℝ)
    (vorher : muster k x = muster k y) :
    muster l x ≠ muster l y ↔
      ∃ c, x c ≠ y c ∧ 120*k ≤ min (x c) (y c) ∧ min (x c) (y c) < 120*l := by
  rw [unterscheidbar hl]
  constructor
  · rintro ⟨c,ne,h⟩
    exact ⟨c,ne,((gleich hk).mp (congrFun vorher c)).resolve_left ne,h⟩
  · rintro ⟨c,ne,_,h⟩
    exact ⟨c,ne,h⟩

/-- Nachträgliches Skalieren einer bereits gekappten Aufzeichnung
kann deren Gleichheiten nicht mehr auflösen. -/
theorem nachtraeglich (k : ℝ) (x y : C → ℝ) (h : muster 1 x = muster 1 y) :
    muster k (muster 1 x) = muster k (muster 1 y) := congrArg (muster k) h

theorem stufen :
    [1,2,4,8,16].map (fun k : ℝ => 120*k) = [120,240,480,960,1920] := by
  norm_num

/-- Selbst wenn man den gemeinsamen Faktor herausrechnet und dadurch
alle L1-Abstände nur wachsen können, können sie unterschiedlich wachsen. -/
theorem kanalabstand (hk : 0 < k) (ordnung : k ≤ l) (r s : ℝ) :
    k * |rate k r - rate k s| ≤ l * |rate l r - rate l s| := by
  have hl := hk.trans_le ordnung
  have h : 120*k ≤ 120*l := by linarith
  rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk, mul_sub, grenze hk, grenze hk,
    ← abs_of_pos hl, ← abs_mul, abs_of_pos hl, mul_sub, grenze hl, grenze hl]
  simp only [min_def]
  split_ifs <;> grind [abs_eq_max_neg]

variable [Fintype C]

def l1 (k : ℝ) (x y : C → ℝ) := ∑ c, |rate k (x c) - rate k (y c)|

theorem abstand (hk : 0 < k) (ordnung : k ≤ l) (x y : C → ℝ) :
    k * l1 k x y ≤ l * l1 l x y := by
  unfold l1
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => kanalabstand hk ordnung (x c) (y c)

variable [DecidableEq C]

def einzeln (c : C) (r : ℝ) := fun j => if j = c then r else 0

theorem ein_kanal (c : C) (k r s : ℝ) :
    l1 k (einzeln c r) (einzeln c s) = |rate k r - rate k s| := by
  unfold l1
  rw [Finset.sum_eq_single c]
  · simp [einzeln]
  · intro j _ ne
    simp [einzeln,ne]
  · simp

/-- Ein Archiv mit zwei verschiedenen Tasten. Die Anfrage hat die
richtige Taste der ersten Vorlage. Bei k gleich eins gewinnt diese,
bei k gleich zwei die falsche. Alle übrigen Kanäle bleiben null.
Beide Entscheidungen sind strikt und benötigen keine Bindungsregel. -/
theorem gegenbeispiel (c : C) :
    let anfrage := einzeln c 120
    let richtig := einzeln c 200
    let falsch := einzeln c 110
    muster 1 anfrage = muster 1 richtig ∧ muster 2 anfrage ≠ muster 2 richtig ∧
    l1 1 anfrage richtig = 0 ∧ l1 1 anfrage falsch = 10 ∧
    l1 2 anfrage richtig = 40 ∧ l1 2 anfrage falsch = 5 ∧
    l1 1 anfrage richtig < l1 1 anfrage falsch ∧
    l1 2 anfrage falsch < l1 2 anfrage richtig := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · funext j
    by_cases h : j = c <;> norm_num [muster,einzeln,h,rate,min_def]
  · intro gleichheit
    have := congrFun gleichheit c
    norm_num [muster,einzeln,rate,min_def] at this
  · simp only [ein_kanal]
    norm_num [rate,min_def]

end
end Research.ExposureCap
