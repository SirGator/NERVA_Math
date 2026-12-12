import Mathlib

/-! H130. Ideale Phasenrechnung für den deterministischen Ratensensor.
Die Rate bei t gilt von t bis t+1 Mikrosekunden. Gezählt wird in (a,b].
Ein am rechten Rand fälliger Impuls gehört noch zur bisherigen Rate.
Die Phase wird zwischen Fenstern und bei Ratenwechseln weitergetragen.
Keine Aussage über Gleitkommafehler, Zeitüberlauf, Poisson-Ziehungen,
Refraktärfilter oder die spätere Motorentscheidung. -/
namespace Research.ExposurePhase
noncomputable section

structure Verlauf where
  start : ℕ
  hz : ℕ → ℝ
  nichtnegativ : ∀ t, 0 ≤ hz t
  begrenzt : ∀ t, hz t ≤ 1000000

variable (v : Verlauf)

def masse (t : ℕ) := ∑ i ∈ Finset.Ico v.start t, v.hz i / 1000000
def gesamt (t : ℕ) := ⌊masse v t⌋₊
def rest (t : ℕ) := masse v t - gesamt v t
def anzahl (a b : ℕ) := gesamt v b - gesamt v a
def integral (a b : ℕ) := ∑ i ∈ Finset.Ico (max v.start a) b, v.hz i / 1000000

theorem einschalten {t : ℕ} (h : t ≤ v.start) :
    masse v t = 0 ∧ gesamt v t = 0 ∧ rest v t = 0 := by
  simp [rest,gesamt,masse,Finset.Ico_eq_empty_of_le h]

theorem phase (t : ℕ) : 0 ≤ rest v t ∧ rest v t < 1 := by
  have pos : 0 ≤ masse v t := Finset.sum_nonneg fun i _ =>
    div_nonneg (v.nichtnegativ i) (by norm_num)
  unfold rest gesamt
  exact ⟨sub_nonneg.mpr (Nat.floor_le pos),by linarith [Nat.lt_floor_add_one (masse v t)]⟩

theorem monoton : Monotone (gesamt v) := by
  intro a b h
  apply Nat.floor_mono
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right h)
    fun i _ _ => div_nonneg (v.nichtnegativ i) (by norm_num)

theorem teilung {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    anzahl v a b + anzahl v b c = anzahl v a c := by
  have one := monoton v ab
  have two := monoton v bc
  unfold anzahl
  omega

theorem flaeche {a b : ℕ} (ab : a ≤ b) :
    masse v a + integral v a b = masse v b := by
  unfold integral
  rcases le_total a v.start with h | h
  · rw [(einschalten v h).1,max_eq_left h,zero_add]
    rfl
  · rw [max_eq_right h]
    exact Finset.sum_Ico_consecutive _ h ab

/-- Die Abweichung ist eine Differenz zweier Restphasen. Sie wächst
auch bei beliebig vielen Ratenänderungen nicht mit der Fensterzahl. -/
theorem bilanz {a b : ℕ} (ab : a ≤ b) :
    (anzahl v a b : ℝ) - integral v a b = rest v a - rest v b := by
  unfold anzahl rest
  rw [Nat.cast_sub (monoton v ab)]
  linarith [flaeche v ab]

theorem fehler {a b : ℕ} (ab : a ≤ b) : |(anzahl v a b : ℝ) - integral v a b| < 1 := by
  rw [bilanz v ab, abs_lt]
  constructor <;> linarith [phase v a, phase v b]

theorem fortsetzung {a b : ℕ} (ab : a ≤ b) :
    ⌊rest v a + integral v a b⌋₊ = anzahl v a b := by
  have eq := bilanz v ab
  have nonneg : 0 ≤ rest v a + integral v a b := by
    linarith [(phase v b).1, Nat.cast_nonneg (α := ℝ) (anzahl v a b)]
  rw [Nat.floor_eq_iff nonneg]
  constructor <;> linarith [phase v b]

/-- Wegen der oberen Rate passt höchstens ein Impuls in eine Mikrosekunde. -/
theorem schritt (t : ℕ) : anzahl v t (t+1) ≤ 1 := by
  have h := fehler v (Nat.le_succ t)
  have cap : integral v t (t+1) ≤ 1 := by
    calc
      _ ≤ ∑ _i ∈ Finset.Ico (max v.start t) (t+1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by linarith [v.begrenzt i]
      _ ≤ 1 := by
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
        exact_mod_cast (show t+1 - max v.start t ≤ 1 by omega)
  have le : (anzahl v t (t+1) : ℝ) < 2 := by linarith [(abs_lt.mp h).2]
  have lt : anzahl v t (t+1) < 2 := by exact_mod_cast le
  omega

/-- Ab Einschaltung bei 100 ms wird 2 Hz gehalten. Zwei 320-ms-Fenster
haben die gleiche Fläche, aber nur das zweite enthält einen Impuls.
Ein Neustart nach dem ersten Fenster würde diesen Impuls verlieren. -/
private def zwei (beginn : ℕ) : Verlauf :=
  ⟨beginn,fun _ => 2,fun _ => by norm_num,fun _ => by norm_num⟩

private theorem masse_zwei (beginn t : ℕ) :
    masse (zwei beginn) t = ((t - beginn : ℕ) : ℝ) * (2/1000000) := by
  simp [masse,zwei,Nat.card_Ico,nsmul_eq_mul]

theorem neustart :
    integral (zwei 100000) 100000 420000 = 16/25 ∧
    integral (zwei 100000) 420000 740000 = 16/25 ∧
    anzahl (zwei 100000) 100000 420000 = 0 ∧
    anzahl (zwei 100000) 420000 740000 = 1 ∧
    anzahl (zwei 420000) 420000 740000 = 0 := by
  simp only [anzahl,gesamt,masse_zwei,integral]
  norm_num [zwei,max_def]

/-! Anwendung auf die passive Zuordnung aus H129. Die Anfangsphasen
der Anfrage und aller Archivbilder dürfen verschieden sein. -/

structure Fenster where
  kanal : Verlauf
  a : ℕ
  b : ℕ
  geordnet : a ≤ b

def ideal (w : Fenster) := integral w.kanal w.a w.b
def diskret (w : Fenster) : ℝ := anzahl w.kanal w.a w.b

theorem still (w : Fenster) (h : ideal w ≤ 0) : diskret w = 0 := by
  have bound := (abs_lt.mp (fehler w.kanal w.geordnet)).2
  unfold ideal at h
  have lt : (anzahl w.kanal w.a w.b : ℝ) < 1 := by linarith
  have zero : anzahl w.kanal w.a w.b = 0 := Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ (by exact_mod_cast lt : anzahl w.kanal w.a w.b < 1))
  simp [diskret,zero]

variable {C : Type} [Fintype C]
abbrev Bild (C : Type) := C → Fenster

def aktiv (x : Bild C) : ℝ :=
  (Finset.univ.filter fun c => 0 < ideal (x c)).card

def l1 (x y : C → ℝ) := ∑ c, |x c - y c|

theorem radius (x : Bild C) : l1 (diskret ∘ x) (ideal ∘ x) ≤ aktiv x := by
  unfold aktiv
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro c _
  change |diskret (x c) - ideal (x c)| ≤ _
  split
  · rw [Nat.cast_one]
    exact (fehler _ (x c).geordnet).le
  · rename_i h
    have le := le_of_not_gt h
    have nn : 0 ≤ ideal (x c) := by
      unfold ideal integral
      exact Finset.sum_nonneg fun i _ => div_nonneg ((x c).kanal.nichtnegativ i) (by norm_num)
    simp [still _ le, le_antisymm le nn]

def abstand (wert : Fenster → ℝ) (x y : Bild C) := l1 (wert ∘ x) (wert ∘ y)

theorem abweichung (x y : Bild C) :
    |abstand diskret x y - abstand ideal x y| ≤ aktiv x + aktiv y := by
  apply le_trans _ (add_le_add (radius x) (radius y))
  unfold abstand l1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro c _
  apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

/-- Abstände in Einheiten integrierter Raten. Die Unsicherheit der
Anfrage zählt doppelt, die jeder beteiligten Vorlage einfach. Bei
ausreichender Marge melden alle nächsten Nachbarn dieselbe Taste. -/
theorem stabil {I K : Type} (archiv : Finset I) (taste : I → K) (bild : I → Bild C)
    (anfrage : Bild C) {i : I} (hi : i ∈ archiv)
    (marge : ∀ j ∈ archiv, taste j ≠ taste i →
      abstand ideal anfrage (bild i) + 2 * aktiv anfrage + aktiv (bild i) + aktiv (bild j)
        < abstand ideal anfrage (bild j)) :
    let nah := fun j => j ∈ archiv ∧ ∀ l ∈ archiv,
      abstand diskret anfrage (bild j) ≤ abstand diskret anfrage (bild l)
    (∃ j, nah j) ∧ ∀ j, nah j → taste j = taste i := by
  intro nah
  obtain ⟨j,hj,best⟩ :=
    Finset.exists_min_image archiv (fun l => abstand diskret anfrage (bild l)) ⟨i,hi⟩
  refine ⟨⟨j,hj,best⟩,?_⟩
  intro l hl
  by_contra falsch
  have rechts := (abs_le.mp (abweichung anfrage (bild i))).2
  have links := (abs_le.mp (abweichung anfrage (bild l))).1
  linarith [hl.2 i hi, marge l hl.1 falsch]

end
end Research.ExposurePhase
