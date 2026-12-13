import Mathlib

/-!
H203. Eine lokale Zelle hat ihre eigene Tastenkopie. Ihr Antrieb
liest die bereits leitenden Kontakte vor der Gewichtsänderung.
H201 und die Basis werden mit der gleichen Hemmung aus H199
verglichen. Die Aussagen betreffen den lokalen Impuls. Er ist
keine Aussage über die Wahl des Motors oder künftige Bilder.
-/
namespace Research.LiveProvisional
open Finset
open scoped symmDiff

structure Zustand (I : Type) where
  w : I → ℕ
  leitet : Finset I

structure Eingabe (I : Type) where
  muster : Finset I
  kopie : Bool
  lernen : Bool

variable {I : Type} [Fintype I] [DecidableEq I]

def gueltig (s : Zustand I) :=
  ∀ i, s.w i ≤ 4 ∧ (i ∈ s.leitet → 1 ≤ s.w i) ∧ (2 ≤ s.w i → i ∈ s.leitet)

def basis (w : I → ℕ) := univ.filter fun i => 1 ≤ w i
def still (s : Zustand I) := basis s.w \ s.leitet

def update (w : I → ℕ) (x : Eingabe I) (i : I) :=
  if x.kopie = true ∧ x.lernen = true then
    if i ∈ x.muster then min 4 (w i + 1) else w i - 1
  else w i

def schritt (s : Zustand I) (x : Eingabe I) : Zustand I :=
  if x.kopie = true ∧ x.lernen = true then
    let w := update s.w x
    ⟨w, univ.filter fun i => 2 ≤ w i ∨ (1 ≤ w i ∧
      ((¬ ∃ j, 2 ≤ s.w j) ∨ i ∈ s.leitet))⟩
  else s

theorem gewicht (s : Zustand I) (x : Eingabe I) :
    (schritt s x).w = update s.w x := by
  unfold schritt
  split
  · rfl
  next h =>
    funext i
    simp [update, h]

theorem eingefroren (s : Zustand I) (x : Eingabe I)
    (h : x.kopie = false ∨ x.lernen = false) : schritt s x = s := by
  rcases h with h | h <;> simp [schritt, h]

private theorem aktiv (s : Zustand I) (x : Eingabe I)
    (h : x.kopie = true ∧ x.lernen = true) (i : I) :
    i ∈ (schritt s x).leitet ↔ 2 ≤ update s.w x i ∨
      1 ≤ update s.w x i ∧ ((¬ ∃ j, 2 ≤ s.w j) ∨ i ∈ s.leitet) := by
  rw [schritt, ite_eq_left h]
  dsimp only
  rw [mem_filter, and_iff_right (mem_univ i)]

theorem erhaltung (s : Zustand I) (hs : gueltig s) (x : Eingabe I) :
    gueltig (schritt s x) := by
  by_cases h : x.kopie = true ∧ x.lernen = true
  · intro i
    have := (hs i).1
    rw [gewicht, aktiv s x h, update, ite_eq_left h]
    split <;> omega
  · simpa only [schritt, ite_eq_right h] using hs

/-- Nach einer lernenden Kopie fehlen genau die von null auf eins
gestiegenen Kontakte, sofern vor der Änderung mindestens ein
anderer Kontakt derselben Zelle Gewicht zwei oder mehr hatte. -/
theorem neu (s : Zustand I) (hs : gueltig s) (x : Eingabe I)
    (h : x.kopie = true ∧ x.lernen = true) (i : I) :
    i ∈ still (schritt s x) ↔
      i ∈ x.muster ∧ s.w i = 0 ∧ ∃ j, 2 ≤ s.w j := by
  obtain ⟨_, hp, hh⟩ := hs i
  rw [still, mem_sdiff, basis, mem_filter, and_iff_right (mem_univ i), gewicht,
    aktiv s x h, update, ite_eq_left h]
  by_cases hi : i ∈ x.muster <;> by_cases he : ∃ j, 2 ≤ s.w j <;>
    by_cases hl : i ∈ s.leitet <;> simp [hi, he, hl] at hp hh ⊢ <;> omega

theorem ein_bit (s : Zustand I) (hs : gueltig s) (i : I) :
    i ∈ still s ↔ s.w i = 1 ∧ i ∉ s.leitet := by
  have h := (hs i).2.2
  rw [still, mem_sdiff, basis, mem_filter, and_iff_right (mem_univ i)]
  by_cases hi : i ∈ s.leitet <;> simp [hi] at h ⊢
  omega

/-- Das zusätzliche Bit kodiert Stille und wird nur für Gewicht
eins benötigt. Die vollständige Leitungsmaske lässt sich daraus
ohne Informationsverlust rekonstruieren. -/
theorem maske (s : Zustand I) (hs : gueltig s) :
    basis s.w \ still s = s.leitet := by
  ext i
  rw [mem_sdiff, still, mem_sdiff, basis, mem_filter, and_iff_right (mem_univ i)]
  exact ⟨fun h => by_contradiction fun hn => h.2 ⟨h.1, hn⟩,
    fun h => ⟨(hs i).2.1 h, fun hn => hn.2 h⟩⟩

theorem rueckweg (w : I → ℕ) (E : Finset I) (h : ∀ i ∈ E, w i = 1) :
    still ⟨w, basis w \ E⟩ = E := by
  ext i
  simp only [still, mem_sdiff]
  by_cases hi : i ∈ E
  · have hb : i ∈ basis w := mem_filter.mpr ⟨mem_univ _, (h i hi).ge⟩
    simp [hi, hb]
  · simp [hi]

section Verlauf

def lauf {S : Type} (f : S → Eingabe I → S) (s : S) (xs : ℕ → Eingabe I) : ℕ → S
  | 0 => s
  | n+1 => f (lauf f s xs n) (xs n)

theorem gemeinsam (s : Zustand I) (hs : gueltig s) (xs ys : ℕ → Eingabe I)
    (n : ℕ) (he : ∀ j < n, xs j = ys j) :
    gueltig (lauf schritt s xs n) ∧ (lauf schritt s xs n).w = lauf update s.w ys n := by
  induction n with
  | zero => exact ⟨hs, rfl⟩
  | succ n ih =>
    obtain ⟨hg, hw⟩ := ih (fun j hj => he j (by omega))
    exact ⟨erhaltung _ hg _, by rw [lauf, lauf, gewicht, hw, he n (by omega)]⟩

variable {K : Type} [DecidableEq K]

def eingang (p : K) (bilder : ℕ → Finset I) (lernen : ℕ → Bool)
    (anfang : Option K) (aktion : ℕ → Option K) (t : ℕ) : Eingabe I :=
  ⟨bilder t, decide ((match t with | 0 => anfang | j+1 => aktion j) = some p), lernen t⟩

/-- Bei gleichen Bildern, Lernfreigaben und Anfangswerten reicht
Gleichheit der bereits ausgeführten Tasten einschließlich Pausen.
Eine erstmals in t andere Aktion tritt erst im Eingang von t+1 auf.
Die Gewichte stimmen daher auch nach dem Update in t noch überein. -/
theorem bis_wahl (p : K) (s : Zustand I) (hs : gueltig s) (bilder : ℕ → Finset I)
    (lernen : ℕ → Bool) (anfang : Option K) (a b : ℕ → Option K) (t : ℕ)
    (bisher : ∀ j < t, a j = b j) :
    let xs := eingang p bilder lernen anfang a
    let ys := eingang p bilder lernen anfang b
    xs t = ys t ∧ (lauf schritt s xs t).w = lauf update s.w ys t ∧
      (lauf schritt s xs (t+1)).w = lauf update s.w ys (t+1) := by
  have h (j : ℕ) (hj : j < t+1) :
      eingang p bilder lernen anfang a j = eingang p bilder lernen anfang b j := by
    cases j with
    | zero => rfl
    | succ j => simp [eingang, bisher j (by omega)]
  exact ⟨h t (by omega), (gemeinsam s hs _ _ t (fun j hj => h j (by omega))).2,
    (gemeinsam s hs _ _ (t+1) h).2⟩

end Verlauf

section Schwelle

def antrieb (L X : Finset I) (kopie : Bool) : ℤ :=
  (X.card : ℤ) - 16 * ((X ∆ L).card : ℤ) - (if kopie then 128 else 0)

omit [Fintype I] in
theorem spielraum (L X : Finset I) (k : Bool) :
    8 ≤ antrieb L X k ↔
      (if k then 136 else 8) + 16 * ((X ∆ L).card : ℤ) ≤ X.card := by
  unfold antrieb
  cases k <;> simp <;> omega

omit [Fintype I] in
private theorem schnitt (L X : Finset I) (k : Bool) :
    antrieb L X k = 32 * ((L ∩ X).card : ℤ) - 16 * L.card - 15 * X.card -
      (if k then 128 else 0) := by
  have hd : Disjoint (X \ L) (L \ X) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have hl := card_inter_add_card_sdiff L X
  have hx := card_inter_add_card_sdiff X L
  rw [inter_comm X L] at hx
  rw [antrieb, Finset.symmDiff_def, card_union_of_disjoint hd]
  omega

def saldo (E X : Finset I) : ℤ := ((E \ X).card : ℤ) - (E ∩ X).card

/-- Ein fehlender Kontakt außerhalb von X entfernt eine Abweichung.
Ein fehlender Kontakt in X erzeugt eine. Die identische Hemmung fällt
in der Differenz weg, bleibt aber für den Schwellenvergleich wirksam. -/
theorem differenz (s : Zustand I) (hs : gueltig s) (X : Finset I) (k : Bool) :
    antrieb s.leitet X k =
      antrieb (basis s.w) X k + 16 * saldo (still s) X := by
  have hd : Disjoint s.leitet (still s) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hi : Disjoint (s.leitet ∩ X) (still s ∩ X) :=
    hd.mono inter_subset_left inter_subset_left
  have hu : basis s.w = s.leitet ∪ still s := by
    ext i
    rw [mem_union, still, mem_sdiff]
    have sub : i ∈ s.leitet → i ∈ basis s.w := fun h =>
      mem_filter.mpr ⟨mem_univ _, (hs i).2.1 h⟩
    tauto
  have := card_inter_add_card_sdiff (still s) X
  rw [hu, schnitt, schnitt, union_inter_distrib_right, card_union_of_disjoint hi,
    card_union_of_disjoint hd, saldo]
  omega

theorem schranke (s : Zustand I) (hs : gueltig s) (X : Finset I) (k : Bool) :
    |antrieb s.leitet X k - antrieb (basis s.w) X k| ≤ 16 * ((still s).card : ℤ) := by
  have := card_inter_add_card_sdiff (still s) X
  rw [differenz s hs, saldo, abs_le]
  omega

/-- Bei ganzzahligem Antrieb ist sieben der höchste stille Wert.
Deshalb sind die beiden kritischen Abstände verschieden. -/
theorem wechsel (s : Zustand I) (hs : gueltig s) (X : Finset I) (k : Bool) :
    let b := antrieb (basis s.w) X k
    let p := antrieb s.leitet X k
    let d := 16 * saldo (still s) X
    ((b < 8 ∧ 8 ≤ p) ↔ b < 8 ∧ 8 - b ≤ d) ∧
    ((8 ≤ b ∧ p < 8) ↔ 8 ≤ b ∧ b - 7 ≤ -d) := by
  dsimp only
  rw [differenz s hs]
  omega

/-- Zwei rechnerische Abfragen desselben Zustands bei eigener Kopie.
Schon ein einziger stiller Kontakt kann je nach Bild den lokalen
Impuls ermöglichen oder verhindern. Die Zahlen sind Bedingungen
eines Beispiels, keine gemessenen Häufigkeiten. -/
theorem beispiel (s : Zustand I) (hs : gueltig s) (hl : s.leitet.card = 136)
    (he : (still s).card = 1) :
    let b := basis s.w
    let p := s.leitet
    antrieb b p true = -8 ∧ antrieb p p true = 8 ∧
      antrieb b b true = 9 ∧ antrieb p b true = -7 := by
  have sub : s.leitet ⊆ basis s.w :=
    fun {_} h => mem_filter.mpr ⟨mem_univ _, (hs _).2.1 h⟩
  have hb : (basis s.w).card = 137 := by
    have := card_sdiff_add_card_eq_card sub
    unfold still at he
    omega
  have leer := sdiff_eq_empty_iff_subset.mpr sub
  unfold still at he
  dsimp only
  norm_num [antrieb, Finset.symmDiff_def, leer, he, hl, hb]

end Schwelle
end Research.LiveProvisional
