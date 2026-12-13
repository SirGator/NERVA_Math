import Mathlib

/-!
H213. In genau einem Pixel kann die Differenz der gedämpften
Kanalsummen eine der beiden Schwellen erreichen. Alle anderen Pixel
bleiben unterhalb der Schwellen. Die Bildgrenze beschränkt die
möglichen Zentren der 3×3-Felder wie in local_pattern.py.

Untersucht wird die eigene lokale Zelle bei einer zum Lernen
freigegebenen Tastenkopie. Der getrennte Abruf von Y vor und nach
dem Lernen erfolgt ohne Kopie. Aussagen über die übrige Aktivität
oder die Wahl einer Taste folgen daraus nicht.
-/
namespace Research.SinglePixel
open Finset
open scoped symmDiff

abbrev Richtung := Fin 9
abbrev Merkmal := Fin 1024

/-- Spalte und Zeile des Zentrums, wenn der Pixel (x,y) an Stelle i liegt. -/
def zentrum (x y : ℤ) (i : Richtung) : ℤ × ℤ :=
  (x + 1 - (i.val % 3 : ℕ), y + 1 - (i.val / 3 : ℕ))

theorem getrennt (x y : ℤ) : Function.Injective (zentrum x y) := by
  intro i j h
  simp only [zentrum, Prod.mk.injEq] at h
  apply Fin.ext
  omega

def sichtbar (breite hoehe x y : ℤ) : Finset Richtung :=
  univ.filter fun i =>
    let c := zentrum x y i
    0 ≤ c.1 ∧ c.1 < breite ∧ 0 ≤ c.2 ∧ c.2 < hoehe

/-- Pro Zentrum kommt höchstens ein Bit an. Die Summe ist daher
bereits der Wert der bitweisen Vereinigung. -/
def bits (x y : ℤ) (c : ℤ × ℤ) : ℕ :=
  ∑ i ∈ univ.filter (fun i => zentrum x y i = c), 2 ^ i.val

theorem ein_bit (x y : ℤ) (i : Richtung) :
    bits x y (zentrum x y i) = 2 ^ i.val := by
  have h : univ.filter (fun j => zentrum x y j = zentrum x y i) = {i} := by
    ext j
    simp [(getrennt x y).eq_iff]
  simp [bits, h]

theorem kein_bit (x y : ℤ) (c : ℤ × ℤ) (h : ∀ i, zentrum x y i ≠ c) :
    bits x y c = 0 := by
  simp [bits, h]

def adresse (hell : Bool) (i : Richtung) : Merkmal :=
  ⟨(if hell then 0 else 512) + 2 ^ i.val, by
    have h : (2 : ℕ) ^ i.val < 512 := pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) i.isLt
    split <;> omega⟩

theorem verschiedene_bits (hell : Bool) : Function.Injective (adresse hell) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [adresse, Nat.add_left_cancel_iff] at e
  exact Fin.ext ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective e)

theorem verschiedene_vorzeichen (i j : Richtung) : adresse true i ≠ adresse false j := by
  have h : (2 : ℕ) ^ i.val < 512 := pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) i.isLt
  intro e
  have := congrArg Fin.val e
  simp [adresse] at this
  rw [this] at h
  exact (not_lt.mpr (Nat.le_add_right 512 _)) h

def pixel (breite hoehe x y delta : ℤ) : Finset Merkmal :=
  if 72 ≤ delta ∨ delta ≤ -72 then
    (sichtbar breite hoehe x y).image (adresse (decide (72 ≤ delta)))
  else ∅

theorem keine_aenderung (b h x y d : ℤ) (hd : -72 < d ∧ d < 72) :
    pixel b h x y d = ∅ := by
  rw [pixel, ite_eq_right (by omega)]

theorem anzahl (b h x y d : ℤ) (hd : 72 ≤ d ∨ d ≤ -72) :
    (pixel b h x y d).card = (sichtbar b h x y).card := by
  rw [pixel, ite_eq_left hd, card_image_of_injective _ (verschiedene_bits _)]

theorem hoechstens_neun (b h x y d : ℤ) : (pixel b h x y d).card ≤ 9 := by
  by_cases hd : 72 ≤ d ∨ d ≤ -72
  · rw [anzahl b h x y d hd]
    simpa [Richtung] using card_le_univ (sichtbar b h x y)
  · simp [pixel, hd]

theorem im_bild (b h x y d : ℤ) (hx : 0 ≤ x ∧ x < b) (hy : 0 ≤ y ∧ y < h)
    (hd : 72 ≤ d ∨ d ≤ -72) : (pixel b h x y d).Nonempty := by
  rw [← card_pos, anzahl _ _ _ _ _ hd, card_pos]
  refine ⟨4, ?_⟩
  simp [sichtbar, zentrum]
  omega

theorem innen (b h x y d : ℤ) (hx : 1 ≤ x ∧ x+1 < b) (hy : 1 ≤ y ∧ y+1 < h)
    (hd : 72 ≤ d ∨ d ≤ -72) : (pixel b h x y d).card = 9 := by
  have voll : sichtbar b h x y = univ := by
    ext i
    simp [sichtbar, zentrum]
    omega
  rw [anzahl b h x y d hd, voll]
  simp [Richtung]

structure Zustand where
  w : Merkmal → ℕ
  leitet : Finset Merkmal

def vorlaeufig (Y : Finset Merkmal) : Zustand :=
  ⟨fun i => if i ∈ Y then 1 else 0, Y⟩

def antrieb (s : Zustand) (Y : Finset Merkmal) : ℤ :=
  (Y.card : ℤ) - 16 * ((Y ∆ s.leitet).card : ℤ)

/-- H210 bei Grenze 0. Bei Grenze 9 bleiben auch alle ein bis neun
Merkmale umfassenden Eingaben ohne lokale Kontaktänderung. -/
def lernen (grenze : ℕ) (s : Zustand) (A : Finset Merkmal) : Zustand :=
  if A.card ≤ grenze then s else
    let w := fun i => if i ∈ A then min 4 (s.w i + 1) else s.w i - 1
    ⟨w, univ.filter fun i => 2 ≤ w i ∨ (1 ≤ w i ∧
      ((¬ ∃ j, 2 ≤ s.w j) ∨ i ∈ s.leitet))⟩

theorem leer (s : Zustand) (g : ℕ) : lernen g s ∅ = s := by
  simp [lernen]

theorem wirkung (A Y : Finset Merkmal) (g : ℕ) (ha : g < A.card) :
    (lernen g (vorlaeufig Y) A).leitet = A := by
  have alt : ¬ ∃ j, 2 ≤ (vorlaeufig Y).w j := by
    rintro ⟨j,h⟩
    simp only [vorlaeufig] at h
    split at h <;> omega
  rw [lernen, ite_eq_right (not_le.mpr ha)]
  ext i
  simp only [mem_filter, mem_univ, alt]
  by_cases a : i ∈ A <;> by_cases y : i ∈ Y <;> simp [vorlaeufig, a, y]

theorem vorher (Y : Finset Merkmal) : antrieb (vorlaeufig Y) Y = Y.card := by
  simp [antrieb, vorlaeufig]

theorem schranke (s : Zustand) (Y : Finset Merkmal) :
    antrieb s Y ≤ 16 * (s.leitet.card : ℤ) - 15 * (Y.card : ℤ) := by
  have sub : Y ⊆ (Y ∆ s.leitet) ∪ s.leitet := by
    intro i hi
    by_cases h : i ∈ s.leitet <;> simp [Finset.symmDiff_def, hi, h]
  have := (card_le_card sub).trans (card_union_le _ _)
  unfold antrieb
  omega

theorem scharf (s : Zustand) (Y : Finset Merkmal) (h : s.leitet ⊆ Y) :
    antrieb s Y = 16 * (s.leitet.card : ℤ) - 15 * (Y.card : ℤ) := by
  have := card_le_card h
  rw [antrieb, symmDiff_comm, symmDiff_of_le (show s.leitet ≤ Y from h), card_sdiff_of_subset h]
  omega

theorem verlust (A Y : Finset Merkmal) (g : ℕ) (ha : g < A.card)
    (hy : 8 ≤ Y.card) (h : 16 * A.card < 15 * Y.card + 8) :
    8 ≤ antrieb (vorlaeufig Y) Y ∧ antrieb (lernen g (vorlaeufig Y) A) Y < 8 := by
  have bound := schranke (lernen g (vorlaeufig Y) A) Y
  rw [wirkung _ _ _ ha] at bound
  rw [vorher]
  omega

theorem h210 (A Y : Finset Merkmal) (ha : A.Nonempty) (hk : A.card ≤ 9)
    (hy : 10 ≤ Y.card) :
    8 ≤ antrieb (vorlaeufig Y) Y ∧ antrieb (lernen 0 (vorlaeufig Y) A) Y ≤ -6 := by
  have bound := schranke (lernen 0 (vorlaeufig Y) A) Y
  rw [wirkung _ _ _ (card_pos.mpr ha)] at bound
  rw [vorher]
  omega

/-- Ein beliebiger Rand- oder Innenpixel in einem gültigen Bild genügt. -/
theorem einzelpixel (b h x y d : ℤ) (hx : 0 ≤ x ∧ x < b) (hy : 0 ≤ y ∧ y < h)
    (hd : 72 ≤ d ∨ d ≤ -72) (Y : Finset Merkmal) (hY : 11 ≤ Y.card) :
    8 ≤ antrieb (vorlaeufig Y) Y ∧
      antrieb (lernen 0 (vorlaeufig Y) (pixel b h x y d)) Y ≤ -21 := by
  have bound := schranke (lernen 0 (vorlaeufig Y) (pixel b h x y d)) Y
  rw [wirkung _ _ _ (card_pos.mpr (im_bild b h x y d hx hy hd))] at bound
  have := hoechstens_neun b h x y d
  rw [vorher]
  omega

theorem schutz (s : Zustand) (folge : List (Finset Merkmal))
    (h : ∀ A ∈ folge, A.card ≤ 9) : folge.foldl (lernen 9) s = s := by
  induction folge with
  | nil => rfl
  | cons a xs ih =>
    have ha : lernen 9 s a = s := ite_eq_left (h a (by simp))
    rw [List.foldl_cons, ha]
    exact ih fun A hA => h A (List.mem_cons_of_mem _ hA)

/-- Bei neun Zielmerkmalen kann der Treffer erhalten bleiben. Jede
kleinere Sperre als neun lässt diesen Innenpixel zum Lernen zu. -/
theorem neun (g : ℕ) (hg : g < 9) :
    ∃ A : Finset Merkmal, A = pixel 1280 800 2 2 72 ∧ A.card = 9 ∧
      antrieb (lernen g (vorlaeufig A) A) A = 9 ∧
      ∀ Y : Finset Merkmal, 10 ≤ Y.card → antrieb (lernen g (vorlaeufig Y) A) Y < 8 := by
  let A := pixel 1280 800 2 2 72
  have ha : A.card = 9 := innen _ _ _ _ _ (by decide) (by decide) (by decide)
  refine ⟨A,rfl,ha,?_,?_⟩
  · simp [antrieb, wirkung A A g (by omega), ha]
  · intro Y hy
    exact (verlust A Y g (by omega) (by omega) (by omega)).2

section Korrektur

variable (A Y : Finset Merkmal) (ha : A.Nonempty) (hy : Y.Nonempty)

include ha in
theorem nach_stoerung (i : Merkmal) :
    (lernen 0 (vorlaeufig Y) A).w i = if i ∈ A then (if i ∈ Y then 2 else 1) else 0 := by
  rw [lernen, ite_eq_right (not_le.mpr (card_pos.mpr ha))]
  by_cases a : i ∈ A <;> by_cases y : i ∈ Y <;> simp [vorlaeufig, a, y]

include ha in
theorem bestaetigt :
    (∃ i, 2 ≤ (lernen 0 (vorlaeufig Y) A).w i) ↔ (Y ∩ A).Nonempty := by
  change _ ↔ ∃ i, i ∈ Y ∩ A
  apply exists_congr
  intro i
  rw [nach_stoerung A Y ha]
  by_cases a : i ∈ A <;> by_cases y : i ∈ Y <;> simp [a, y]

include ha hy

/-- Nach einer erneuten Y-Kopie haben die gemeinsamen Kontakte
Gewicht drei, die übrigen Y-Kontakte Gewicht eins. Nur bei leerem
Schnitt darf dieses Gewicht schon wieder zur Leitung genügen. -/
theorem erste_korrektur :
    let s := lernen 0 (lernen 0 (vorlaeufig Y) A) Y
    (∀ i, s.w i = if i ∈ Y then (if i ∈ A then 3 else 1) else 0) ∧
    s.leitet = if (Y ∩ A).Nonempty then Y ∩ A else Y := by
  dsimp only
  rw [lernen, ite_eq_right (not_le.mpr (card_pos.mpr hy))]
  constructor
  · intro i
    by_cases a : i ∈ A <;> by_cases y : i ∈ Y <;> simp [nach_stoerung A Y ha, a, y]
  · ext i
    simp only [mem_filter, mem_univ, bestaetigt A Y ha, wirkung A Y 0 (card_pos.mpr ha)]
    by_cases h : (Y ∩ A).Nonempty <;> by_cases a : i ∈ A <;> by_cases y : i ∈ Y <;>
      simp [nach_stoerung A Y ha, h, a, y]

/-- Zwei Y-Kopien nach der Störung stellen die gesamte Y-Leitung her.
Die Gewichte sind dabei höher als im vorläufigen Ausgangszustand. -/
theorem zweite_korrektur :
    let s := lernen 0 (lernen 0 (lernen 0 (vorlaeufig Y) A) Y) Y
    s.leitet = Y ∧ antrieb s Y = Y.card := by
  let t := lernen 0 (lernen 0 (vorlaeufig Y) A) Y
  have hw : ∀ i, t.w i = if i ∈ Y then (if i ∈ A then 3 else 1) else 0 :=
    (erste_korrektur A Y ha hy).1
  have h : (lernen 0 t Y).leitet = Y := by
    rw [lernen, ite_eq_right (not_le.mpr (card_pos.mpr hy))]
    ext i
    by_cases a : i ∈ A <;> by_cases y : i ∈ Y <;> simp [hw, a, y]
  exact ⟨h, by change antrieb (lernen 0 t Y) Y = _; simp [antrieb, h]⟩

end Korrektur

end Research.SinglePixel
