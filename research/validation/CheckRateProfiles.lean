import Mathlib

/-!
H168. Drei Fenster, pro Fenster und Motorzelle zwei mögliche Raten.
Ein Profil ist eine Spalte der Ratenmatrix. Alle Eingänge einschließlich
der Kernankünfte sind fest. Die Motorzellen entwickeln sich bis zur
ersten freien Wahl getrennt, ohne Rückwirkung ihrer Vorschläge.
Diese Voraussetzungen sind im jeweiligen Netz gesondert zu prüfen.
-/
namespace Research.RateProfiles

open Finset

abbrev Fenster := Fin 3
abbrev Zelle := Fin 29
abbrev Profil := Fenster → Bool
abbrev Raten := Zelle → Profil

theorem profile : Fintype.card Profil = 8 := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  decide

theorem matrizen : Fintype.card Raten = 2 ^ 87 := by
  rw [Fintype.card_fun, profile, Fintype.card_fin]
  norm_num

section Rekonstruktion

variable {S X Y : Type}
variable (schritt : Zelle → Fenster → X → Bool → S → S × Y)
variable (eingang : Fenster → Zelle → X) (anfang : Zelle → S)

/-- S enthält alle lokalen Zustände, Y den vollständigen Impulszug eines Fensters. -/
def lauf (m : Raten) : List Fenster → Zelle → S × List Y
  | [] => fun p => (anfang p, [])
  | t :: ts => fun p =>
    let z := lauf m ts p
    let a := schritt p t (eingang t p) (m p t) z.1
    (a.1, a.2 :: z.2)

/-- Fenster werden von rechts nach links abgearbeitet, die neueste Ausgabe steht vorn. -/
theorem spalte (m n : Raten) (p : Zelle) (gleich : m p = n p) (ts : List Fenster) :
    lauf schritt eingang anfang m ts p = lauf schritt eingang anfang n ts p := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [lauf, ih, gleich]

def tabelle (b : Profil) : Zelle → S × List Y :=
  lauf schritt eingang anfang (fun _ => b) [2,1,0]

/-- Aus jedem der acht einheitlichen Läufe wird nur die benötigte Spalte gelesen. -/
theorem acht_laeufe (m : Raten) :
    lauf schritt eingang anfang m [2,1,0] =
      fun p => tabelle schritt eingang anfang (m p) p := by
  funext p
  exact spalte schritt eingang anfang m (fun _ => m p) p rfl [2,1,0]

theorem raenge (m : Raten) (rang : Zelle → S × List Y → ℕ) :
    (fun p => rang p (lauf schritt eingang anfang m [2,1,0] p)) =
      fun p => rang p (tabelle schritt eingang anfang (m p) p) := by
  rw [acht_laeufe]

end Rekonstruktion

/-- Kodierung der Motorordnung aus drei Zahlen. 32 Takte pro Fenster,
jeweils höchstens 256 Ankünfte. Stille erhält immer Rang null. -/
def motorRang (pulse erster ankuenfte : ℕ) : ℕ :=
  if pulse = 0 then 0 else (pulse * 32 + (31 - erster)) * 8193 + ankuenfte

theorem aktiv (n t a : ℕ) : 0 < motorRang n t a ↔ 0 < n := by
  unfold motorRang
  split <;> omega

/-- Nur der Kandidat rechts muss feuern. Ein stummer Mitbewerber verliert
unabhängig von seinem Zeitwert und dem Eingang. -/
theorem ordnung (n t a m u b : ℕ) (hm : 0 < m)
    (ht : t < 32) (hu : u < 32) (ha : a ≤ 8192) (hb : b ≤ 8192) :
    motorRang n t a < motorRang m u b ↔
      n < m ∨ (n = m ∧ (u < t ∨ (t = u ∧ a < b))) := by
  unfold motorRang
  split <;> split <;> omega

section Zaehlen

variable {I B : Type}
variable (A : I → Finset B) (r : I → B → ℕ)

/-- Rang null bedeutet Stille. Ein Gleichstand an der Spitze schließt die Wahl aus. -/
def sieg (p : I) (m : I → B) : Prop :=
  0 < r p (m p) ∧ ∀ i, i ≠ p → r i (m i) < r p (m p)

theorem eindeutig {p q : I} {m : I → B} (hp : sieg r p m) (hq : sieg r q m) : p = q := by
  by_contra h
  exact (hp.2 q (Ne.symm h)).not_ge (hq.2 p h).le

variable [Fintype I] [DecidableEq I]

noncomputable def gewinne (p : I) : Finset (I → B) := by
  classical
  exact (Fintype.piFinset A).filter (sieg r p)

theorem gewinnt (p : I) (m : I → B) :
    m ∈ gewinne A r p ↔ (∀ i, m i ∈ A i) ∧ sieg r p m := by
  simp [gewinne]

variable [DecidableEq B]

/-- A kann je Zelle beliebige Profile ausschließen. Der Gewinner bekommt
genau das gewählte Profil b, andere Zellen dürfen jeden echt niedrigeren
Rang haben. Verschiedene Profile gleichen Ranges zählen einzeln. -/
theorem zaehlung (p : I) :
    #(gewinne A r p) = ∑ b ∈ (A p).filter (fun b => 0 < r p b),
      ∏ i ∈ univ.erase p, #((A i).filter (fun c => r i c < r p b)) := by
  have deckung : (↑(gewinne A r p) : Set (I → B)).MapsTo (fun m => m p)
      ((A p).filter (fun b => 0 < r p b)) := by
    intro m hm
    obtain ⟨alle, ok⟩ := (gewinnt A r p m).mp hm
    exact mem_filter.mpr ⟨alle p, ok.1⟩
  rw [card_eq_sum_card_fiberwise deckung]
  apply sum_congr rfl
  intro b hb
  obtain ⟨aktiv, positiv⟩ := mem_filter.mp hb
  let D := fun i => if i = p then ({b} : Finset B)
                    else (A i).filter (fun c => r i c < r p b)
  have faser : (gewinne A r p).filter (fun m => m p = b) = Fintype.piFinset D := by
    ext m
    rw [mem_filter, gewinnt, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨alle, ok⟩, h⟩ i
      by_cases hi : i = p
      · simp [D, hi, h]
      · simp only [D, ite_eq_right hi]
        exact mem_filter.mpr ⟨alle i, h ▸ ok.2 i hi⟩
    · intro alle
      have h : m p = b := by simpa [D] using alle p
      have rest (i : I) (hi : i ≠ p) : m i ∈ A i ∧ r i (m i) < r p b := by
        simpa [D, hi] using alle i
      refine ⟨⟨?_, ?_⟩, h⟩
      · intro i
        by_cases hi : i = p
        · rwa [hi, h]
        · exact (rest i hi).1
      · unfold sieg
        rw [h]
        exact ⟨positiv, fun i hi => (rest i hi).2⟩
  rw [faser, Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ p)]
  have eins : #(D p) = 1 := by simp [D]
  rw [eins, mul_one]
  apply prod_congr rfl
  intro i hi
  simp only [D, ite_eq_right (mem_erase.mp hi).1]

/-- Pause umfasst jede zulässige Matrix ohne eindeutigen aktiven Gewinner. -/
noncomputable def pausen : Finset (I → B) :=
  Fintype.piFinset A \ univ.biUnion (gewinne A r)

theorem pause_iff (m : I → B) :
    m ∈ pausen A r ↔ (∀ i, m i ∈ A i) ∧ ∀ p, ¬ sieg r p m := by
  rw [pausen, mem_sdiff, Fintype.mem_piFinset, mem_biUnion]
  constructor
  · rintro ⟨alle, nein⟩
    exact ⟨alle, fun p hp => nein ⟨p, mem_univ p, (gewinnt A r p m).mpr ⟨alle, hp⟩⟩⟩
  · rintro ⟨alle, kein⟩
    refine ⟨alle, ?_⟩
    rintro ⟨p, _, hm⟩
    exact kein p ((gewinnt A r p m).mp hm).2

theorem gesamt : #(pausen A r) + (∑ p, #(gewinne A r p)) = ∏ p, #(A p) := by
  have trennung : (↑(univ : Finset I) : Set I).PairwiseDisjoint (gewinne A r) := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro m hi hj
    exact h (eindeutig r ((gewinnt A r i m).mp hi).2 ((gewinnt A r j m).mp hj).2)
  have enthalten : univ.biUnion (gewinne A r) ⊆ Fintype.piFinset A := by
    intro m hm
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp hm
    exact Fintype.mem_piFinset.mpr ((gewinnt A r p m).mp hp).1
  rw [pausen, ← card_biUnion trennung, card_sdiff_add_card_eq_card enthalten,
    Fintype.card_piFinset]

end Zaehlen

/-- Die an einer einzelnen Zelle in einem Fenster vorgeschriebene Rate
beschränkt allein ihre eigene Spalte. -/
def fest (q : Zelle) (t : Fenster) (b : Bool) (p : Zelle) : Finset Profil :=
  if p = q then univ.filter (fun v => v t = b) else univ

theorem fest_iff (q : Zelle) (t : Fenster) (b : Bool) (m : Raten) :
    m ∈ Fintype.piFinset (fest q t b) ↔ m q t = b := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    simpa [fest] using h q
  · intro h p
    by_cases hp : p = q <;> simp [fest, hp, h]

theorem vier (t : Fenster) (b : Bool) :
    #(univ.filter (fun v : Profil => v t = b)) = 4 := by
  let D := fun j : Fenster => if j = t then ({b} : Finset Bool) else univ
  have beschraenkt : (univ.filter (fun v : Profil => v t = b)) = Fintype.piFinset D := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j = t <;> simp [D, hj, h]
    · intro h
      simpa [D] using h t
  rw [beschraenkt, Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ t)]
  have rest : (∏ j ∈ univ.erase t, #(D j)) = ∏ _j ∈ univ.erase t, 2 := by
    apply prod_congr rfl
    intro j hj
    simp [D, (mem_erase.mp hj).1]
  rw [rest]
  simp [D, card_erase_of_mem, Fenster]

theorem haelfte (q : Zelle) (t : Fenster) (b : Bool) :
    #(Fintype.piFinset (fest q t b)) = 2 ^ 86 := by
  rw [Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ q)]
  have rest : (∏ i ∈ univ.erase q, #(fest q t b i)) = ∏ _i ∈ univ.erase q, 8 := by
    apply prod_congr rfl
    intro i hi
    simp [fest, (mem_erase.mp hi).1]
  rw [rest]
  simp [fest, vier, card_erase_of_mem, Zelle]

end Research.RateProfiles
