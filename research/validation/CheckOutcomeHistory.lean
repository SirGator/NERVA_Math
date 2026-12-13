import Mathlib

/-!
H206. Eine Zelle erhält bei Kopie ihrer eigenen Taste eines von m
beobachteten Änderungsmustern. Die Folgen dürfen beliebig lang sein,
jedes Muster auslassen oder wiederholen und die Reihenfolge wechseln.
Eine neue Erfahrung außerhalb dieses Vorrats erfordert neue Schranken.
Die Zielmenge X dient ausschließlich der nachträglichen Auswertung.
Die Antriebsgrenze gilt vor einem etwaigen zusätzlichen Kopieabzug.
-/
namespace Research.OutcomeHistory
open Finset
open scoped symmDiff

variable {I S C : Type} {m : ℕ} [DecidableEq I]

section Verlauf

variable (V : Fin m → Finset I)

def profil (i : I) (k : Fin m) : Bool := decide (i ∈ V k)

/-- Die Eingänge des Kontakts sind der eigene alte Zustand, ein
Bildbit und derselbe Kontext für sämtliche Kontakte der Zelle.
Der Kontext darf vom gesamten Zellzustand und vom Muster abhängen.
Fenster ohne freigegebene eigene Kopie sind als none enthalten. -/
def schritt (kontext : (I → S) → Fin m → C) (lokal : C → Bool → S → S)
    (s : I → S) : Option (Fin m) → I → S
  | none => s
  | some k => fun i => lokal (kontext s k) (profil V i k) (s i)

theorem ununterscheidbar (kontext : (I → S) → Fin m → C) (lokal : C → Bool → S → S)
    (s : I → S) (xs : List (Option (Fin m))) (i j : I)
    (gleich : profil V i = profil V j) (anfang : s i = s j) :
    xs.foldl (schritt V kontext lokal) s i = xs.foldl (schritt V kontext lokal) s j := by
  induction xs generalizing s with
  | nil => exact anfang
  | cons x xs ih =>
    apply ih
    cases x <;> simp [schritt, gleich, anfang]

theorem gleiches_profil (i j : I) (h : ∀ k, i ∈ V k ↔ j ∈ V k) :
    profil V i = profil V j := by
  funext k
  simp [profil, h k]

end Verlauf

def antrieb (X L : Finset I) : ℤ := (X.card : ℤ) - 16 * ((X ∆ L).card : ℤ)

section Klassen

variable {P : Type} [DecidableEq P] [Fintype I] (f : I → P)

def gruppe (p : P) := univ.filter fun i => f i = p
def einheitlich (L : Finset I) := ∀ i j, f i = f j → (i ∈ L ↔ j ∈ L)

/-- Gezählt werden nur die tatsächlich besetzten Klassen. -/
def minimum (X : Finset I) :=
  ∑ p ∈ univ.image f, min ((gruppe f p ∩ X).card) ((gruppe f p \ X).card)

private theorem zerlegung (X L : Finset I) :
    (X ∆ L).card =
      ∑ p ∈ univ.image f, ((X ∆ L).filter fun i => f i = p).card := by
  apply card_eq_sum_card_fiberwise
  exact fun i _ => mem_image.mpr ⟨i, mem_univ _, rfl⟩

private theorem fehler (X L : Finset I) (p : P) (an : Prop) [Decidable an]
    (h : ∀ i, f i = p → (i ∈ L ↔ an)) :
    ((X ∆ L).filter fun i => f i = p) =
      if an then gruppe f p \ X else gruppe f p ∩ X := by
  ext i
  by_cases hi : f i = p
  · by_cases ha : an <;> simp [mem_symmDiff, gruppe, hi, h i hi, ha]
  · by_cases ha : an <;> simp [gruppe, hi, ha]

/-- Eine Klasse wird ganz oder gar nicht leitend. Jede der beiden
Möglichkeiten verursacht mindestens den kleineren Teil als Fehler. -/
theorem klassengrenze (X L : Finset I) (h : einheitlich f L) :
    minimum f X ≤ (X ∆ L).card := by
  rw [zerlegung f, minimum]
  apply sum_le_sum
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  rw [fehler f X L (f i) (i ∈ L) (fun j hj => h j i hj)]
  split
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- Diese Grenze ist für frei zuweisbare Klassen scharf. Die
Mehrheit je Klasse ist nur ein mathematischer Zeuge und wird
dem Lerner nicht übergeben. Erreichbarkeit durch Lernen bleibt offen. -/
theorem klassenoptimum (X : Finset I) :
    ∃ L, einheitlich f L ∧ (X ∆ L).card = minimum f X := by
  let an := fun p => (gruppe f p \ X).card ≤ (gruppe f p ∩ X).card
  let L := univ.filter fun i => an (f i)
  have hl (i : I) : i ∈ L ↔ an (f i) := by simp [L]
  refine ⟨L, fun i j he => by rw [hl, hl, he], ?_⟩
  rw [zerlegung f, minimum]
  refine sum_congr rfl fun p _ => ?_
  rw [fehler f X L p (an p) (fun i hi => by rw [hl, hi])]
  unfold an
  split <;> omega

end Klassen

variable [Fintype I]

def leitung (lesen : S → Bool) (s : I → S) := univ.filter fun i => lesen (s i)

theorem lernzeit (V : Fin m → Finset I) (kontext : (I → S) → Fin m → C)
    (lokal : C → Bool → S → S) (lesen : S → Bool) (s : I → S)
    (start : ∀ i j, profil V i = profil V j → s i = s j)
    (xs : List (Option (Fin m))) (X : Finset I) :
    let L := leitung lesen (xs.foldl (schritt V kontext lokal) s)
    minimum (profil V) X ≤ (X ∆ L).card ∧
      antrieb X L ≤ (X.card : ℤ) - 16 * minimum (profil V) X := by
  have h := klassengrenze (profil V) X
    (leitung lesen (xs.foldl (schritt V kontext lokal) s)) (by
      intro i j he
      simp only [leitung, mem_filter, mem_univ,
        ununterscheidbar V kontext lokal s xs i j he (start i j he)])
  exact ⟨h, by unfold antrieb; omega⟩

section Ordnung

abbrev Kontakt := ℕ × Bool

def unter (a b : Kontakt) := a.1 ≤ b.1 ∧ b.1 ≤ 4 ∧ (a.2 = true → b.2 = true)

/-- In der Basis leitet jedes positive Gewicht. H201 gestattet
dies nur, wenn vor dem Schritt kein Kontakt derselben Zelle schon
Gewicht zwei oder mehr hat. Diese Freigabe ist zellweit gleich. -/
def freigabe (basis : Bool) (s : I → Kontakt) (_ : Fin m) :=
  basis || decide (¬ ∃ j, 2 ≤ (s j).1)

def staerke (w : ℕ) (x : Bool) := if x then min 4 (w+1) else w-1

def lernen (frei x : Bool) (a : Kontakt) : Kontakt :=
  let w := staerke a.1 x
  (w, decide (2 ≤ w ∨ (1 ≤ w ∧ (frei = true ∨ a.2 = true))))

theorem monoton (frei x y : Bool) (a b : Kontakt)
    (h : unter a b) (hx : x = true → y = true) :
    unter (lernen frei x a) (lernen frei y b) := by
  obtain ⟨hw, hg₀, hl⟩ := h
  have hg : staerke a.1 x ≤ staerke b.1 y := by
    cases x <;> cases y <;> simp [staerke] at hx ⊢ <;> omega
  have hg₁ : staerke b.1 y ≤ 4 := by
    unfold staerke
    split <;> omega
  refine ⟨hg, hg₁, ?_⟩
  simp only [lernen, decide_eq_true_eq]
  rintro (ha | ⟨ha, he⟩)
  · exact Or.inl (ha.trans hg)
  · exact Or.inr ⟨ha.trans hg, he.imp_right hl⟩

variable (V : Fin m → Finset I)

def immer_mit (i j : I) := ∀ k, i ∈ V k → j ∈ V k
def aufwaerts (L : Finset I) := ∀ i j, immer_mit V i j → i ∈ L → j ∈ L

theorem ordnung (basis : Bool) (s : I → Kontakt) (xs : List (Option (Fin m)))
    (i j : I) (h : immer_mit V i j) (hs : unter (s i) (s j)) :
    let z := xs.foldl (schritt V (freigabe basis) lernen) s
    unter (z i) (z j) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    apply ih
    cases x with
    | none => exact hs
    | some k =>
      apply monoton _ _ _ _ _ hs
      simpa only [profil, decide_eq_true_eq] using h k

def aus_leer (basis : Bool) (xs : List (Option (Fin m))) :=
  leitung Prod.snd (xs.foldl (schritt V (freigabe basis) lernen) (fun _ => (0,false)))

theorem ordnung_leer (basis : Bool) (xs : List (Option (Fin m))) :
    aufwaerts V (aus_leer V basis xs) := by
  intro i j h
  simp only [aus_leer, leitung, mem_filter, mem_univ, true_and]
  exact (ordnung V basis (fun _ => (0,false)) xs i j h ⟨le_rfl, by decide, id⟩).2.2

/-- Die linke Seite eines Paares ist erwünscht, die rechte nicht.
Injektive Projektionen und die Trennung durch X schließen eine
Doppelzählung von Kontakten aus. -/
def paarung (X : Finset I) (P : Finset (I × I)) :=
  (∀ p ∈ P, p.1 ∈ X ∧ p.2 ∉ X ∧ immer_mit V p.1 p.2) ∧
    Set.InjOn Prod.fst (P : Set (I × I)) ∧ Set.InjOn Prod.snd (P : Set (I × I))

omit [Fintype I] in
theorem paargrenze (X L : Finset I) (P : Finset (I × I))
    (hp : paarung V X P) (hl : aufwaerts V L) : P.card ≤ (X ∆ L).card := by
  obtain ⟨h, links, rechts⟩ := hp
  let zeuge (p : I × I) := if p.1 ∈ L then p.2 else p.1
  apply card_le_card_of_injOn zeuge
  · intro p h₀
    obtain ⟨hx, hy, ho⟩ := h p h₀
    apply mem_symmDiff.mpr
    unfold zeuge
    split
    next h₁ => exact Or.inr ⟨hl _ _ ho h₁, hy⟩
    next h₁ => exact Or.inl ⟨hx, h₁⟩
  · intro p h₁ q h₂ he
    unfold zeuge at he
    split_ifs at he
    · exact rechts h₁ h₂ he
    · exact False.elim ((h p h₁).2.1 (he.symm ▸ (h q h₂).1))
    · exact False.elim ((h q h₂).2.1 (he ▸ (h p h₁).1))
    · exact links h₁ h₂ he

omit [Fintype I] in
/-- Eine separat geprüfte, ordnungstreue Leitung mit genau so
vielen Fehlern belegt Optimalität unter dieser Bedingung allein. -/
theorem ordnungsoptimum (X Z : Finset I) (P : Finset (I × I))
    (hp : paarung V X P) (hz : aufwaerts V Z) (he : (X ∆ Z).card = P.card) :
    ∃ M, aufwaerts V M ∧ (X ∆ M).card = P.card ∧
      ∀ L, aufwaerts V L → antrieb X L ≤ antrieb X M := by
  refine ⟨Z, hz, he, fun L hl => ?_⟩
  have := paargrenze V X L P hp hl
  unfold antrieb
  omega

theorem antriebsgrenze (basis : Bool) (xs : List (Option (Fin m)))
    (X : Finset I) (P : Finset (I × I)) (hp : paarung V X P) :
    antrieb X (aus_leer V basis xs) ≤ (X.card : ℤ) - 16 * P.card := by
  have := paargrenze V X _ P hp (ordnung_leer V basis xs)
  unfold antrieb
  omega

end Ordnung

omit [Fintype I] in
/-- Die Zahlen sind Bedingungen an die separat gemessenen Bilder
und nachgewiesenen Fehlergrenzen. Beide Werte liegen unter acht. -/
theorem zahlen (X L : Finset I) :
    (X.card = 222 → 14 ≤ (X ∆ L).card → antrieb X L ≤ -2) ∧
    (X.card = 247 → 37 ≤ (X ∆ L).card → antrieb X L ≤ -345) := by
  unfold antrieb
  omega

end Research.OutcomeHistory
