import Mathlib

/-!
H184. Je Beobachtung zählt a alle aktiven Muster und z die Treffer.
Die Zahlen bleiben bei allen Schwellen gleich. Untersucht wird ein
gemeinsamer reeller Schwellenwert für die gesamte Messreihe.
Die Sätze gelten für Eigenschaften, die von der Schwelle nur über
das Erregungsprofil abhängen. Sie prüfen keine aufgezeichneten Daten.
-/
namespace Research.PanelThreshold
open Finset

noncomputable def erregung (a z : ℕ) (θ : ℝ) : ℤ := if θ * a < z then 1 else 0

noncomputable def wert (b : ℕ × ℕ) : ℝ := (b.1 : ℝ) / b.2

/-- Die Auswertung am Bruch b erfolgt mit exakten natürlichen Zahlen. -/
def test (a z : ℕ) (b : ℕ × ℕ) : ℤ := if b.1 * a < z * b.2 then 1 else 0

theorem kreuzprodukt (a z : ℕ) (b : ℕ × ℕ) (hb : 0 < b.2) :
    erregung a z (wert b) = test a z b := by
  have pos : (0 : ℝ) < b.2 := by exact_mod_cast hb
  have iff_lt : wert b * a < z ↔ b.1 * a < z * b.2 := by
    rw [wert, div_mul_eq_mul_div, div_lt_iff₀ pos]
    norm_cast
  simp only [erregung, test, iff_lt]

theorem leer (z : ℕ) (hz : z ≤ 0) (θ : ℝ) : erregung 0 z θ = 0 := by
  simp [erregung, Nat.eq_zero_of_le_zero hz]

theorem gleichstand (a z : ℕ) (ha : 0 < a) : erregung a z (wert (z,a)) = 0 := by
  rw [kreuzprodukt _ _ _ ha]
  simp [test]

variable {I : Type} [Fintype I] (a z : I → ℕ)

/-- Null ist durch 0/1 vertreten. Verschiedene Brüche dürfen denselben
Wert haben. Kein leeres Fenster trägt einen Nenner null ein. -/
def scan : Finset (ℕ × ℕ) :=
  insert (0,1) ((univ.filter fun i => 0 < a i).image fun i => (z i, a i))

theorem eintrag (b : ℕ × ℕ) :
    b ∈ scan a z ↔ b = (0,1) ∨ ∃ i, 0 < a i ∧ (z i, a i) = b := by
  simp [scan]

theorem umfang : (scan a z).card ≤ Fintype.card I + 1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  exact card_image_le.trans (card_le_univ _)

variable (hz : ∀ i, z i ≤ a i)
include hz

theorem gueltig {b : ℕ × ℕ} (hb : b ∈ scan a z) :
    0 < b.2 ∧ wert b ∈ Set.Icc (0 : ℝ) 1 := by
  rcases (eintrag a z b).mp hb with rfl | ⟨i, ha, rfl⟩
  · norm_num [wert]
  · have pos : (0 : ℝ) < a i := by exact_mod_cast ha
    refine ⟨ha, div_nonneg (by positivity) pos.le, ?_⟩
    change (z i : ℝ) / a i ≤ 1
    rw [div_le_iff₀ pos, one_mul]
    exact_mod_cast hz i

/-- Der größte Randwert unterhalb oder auf θ erhält alle Bits zugleich.
Genau am Quotienten ist die strikte Ungleichung bereits falsch. -/
theorem linker_rand (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ b ∈ scan a z, wert b ≤ θ ∧ (∀ c ∈ scan a z, wert c ≤ θ → wert c ≤ wert b) ∧
      (fun i => erregung (a i) (z i) θ) = (fun i => erregung (a i) (z i) (wert b)) := by
  let s := (scan a z).filter fun b => wert b ≤ θ
  have hs : s.Nonempty := by
    refine ⟨(0,1), mem_filter.mpr ⟨mem_insert_self _ _, ?_⟩⟩
    simpa [wert] using hθ.1
  obtain ⟨b, hb, hmax⟩ := exists_max_image s wert hs
  obtain ⟨hb', le⟩ := mem_filter.mp hb
  have oben (c) (hc : c ∈ scan a z) (h : wert c ≤ θ) : wert c ≤ wert b :=
    hmax c (mem_filter.mpr ⟨hc, h⟩)
  refine ⟨b, hb', le, oben, ?_⟩
  funext i
  by_cases ha : 0 < a i
  · have pos : (0 : ℝ) < a i := by exact_mod_cast ha
    have hc : (z i, a i) ∈ scan a z := (eintrag a z _).mpr (.inr ⟨i, ha, rfl⟩)
    have iff_lt : θ < wert (z i, a i) ↔ wert b < wert (z i, a i) := by
      refine ⟨lt_of_le_of_lt le, fun h => ?_⟩
      exact lt_of_not_ge fun hn => h.not_ge (oben (z i, a i) hc hn)
    simp only [wert] at iff_lt
    change θ < (z i : ℝ) / a i ↔ wert b < (z i : ℝ) / a i at iff_lt
    simp only [erregung, ← lt_div_iff₀ pos, iff_lt]
  · have h0 : a i = 0 := by omega
    have hz0 : z i ≤ 0 := h0 ▸ hz i
    rw [h0, leer _ hz0, leer _ hz0]

/-- Jeder reell erreichbare Vektor entsteht durch ganzzahlige Vergleiche
an einem einzigen Kandidaten. Auch die Umkehrung gilt. -/
theorem erreichbar (v : I → ℤ) :
    (∃ θ ∈ Set.Icc (0 : ℝ) 1, (fun i => erregung (a i) (z i) θ) = v) ↔
      ∃ b ∈ scan a z, (fun i => test (a i) (z i) b) = v := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    obtain ⟨b, hb, _, _, h⟩ := linker_rand a z hz θ hθ
    refine ⟨b, hb, ?_⟩
    rw [h]
    funext i
    exact (kreuzprodukt _ _ _ (gueltig a z hz hb).1).symm
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨pos, h⟩ := gueltig a z hz hb
    exact ⟨wert b, h, funext fun _ => kreuzprodukt _ _ _ pos⟩

theorem eigenschaft (P : (I → ℤ) → Prop) :
    (∃ θ ∈ Set.Icc (0 : ℝ) 1, P (fun i => erregung (a i) (z i) θ)) ↔
      ∃ b ∈ scan a z, P (fun i => test (a i) (z i) b) := by
  constructor
  · rintro ⟨θ, hθ, hp⟩
    obtain ⟨b, hb, h⟩ := (erreichbar a z hz _).mp ⟨θ, hθ, rfl⟩
    exact ⟨b, hb, h.symm ▸ hp⟩
  · rintro ⟨b, hb, hp⟩
    obtain ⟨θ, hθ, h⟩ := (erreichbar a z hz _).mpr ⟨b, hb, rfl⟩
    exact ⟨θ, hθ, h.symm ▸ hp⟩

theorem alle (P : (I → ℤ) → Prop) :
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, P (fun i => erregung (a i) (z i) θ)) ↔
      ∀ b ∈ scan a z, P (fun i => test (a i) (z i) b) := by
  simpa using not_congr (eigenschaft a z hz (fun v => ¬ P v))

omit hz in
/-- Ein einziger Bruch für alle Fenster T und Kontakte J. Der Scan
umfasst die Quotienten aus dem gesamten Produkt der beiden Indexmengen. -/
theorem gemeinsam {T J : Type} [Fintype T] [Fintype J] (aktiv : T → ℕ)
    (treffer : T → J → ℕ) (h : ∀ t j, treffer t j ≤ aktiv t) (P : (T → J → ℤ) → Prop) :
    (∃ θ ∈ Set.Icc (0 : ℝ) 1, P (fun t j => erregung (aktiv t) (treffer t j) θ)) ↔
      ∃ b ∈ scan (fun i : T × J => aktiv i.1) (fun i => treffer i.1 i.2),
        P (fun t j => test (aktiv t) (treffer t j) b) :=
  eigenschaft (fun i : T × J => aktiv i.1) (fun i => treffer i.1 i.2)
    (fun i => h i.1 i.2) (fun v => P (fun t j => v (t,j)))

end Research.PanelThreshold
