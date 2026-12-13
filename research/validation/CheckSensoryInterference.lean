import Mathlib

/-!
H209. Verglichen werden die beiden tatsächlich beobachteten Bilder.
Bleibt das Bild gleich, enthält der Änderungseingang keine aktiven
Muster. Eine dennoch eingetroffene eigene Kopie bei eingeschaltetem
Lernen ist eine Beobachtung mit leerer Menge. Fenster ohne Update
derselben lokalen Zelle sind dagegen passiv. Die Auswertung erfährt
von möglichen externen Rücktasten, die Kontaktregel nicht.
-/
namespace Research.SensoryInterference
open Finset
open scoped symmDiff

@[ext] structure Zustand (I : Type) where
  w : I → ℕ
  leitet : Finset I

variable {I : Type} [DecidableEq I] [Fintype I]

def start : Zustand I := ⟨fun _ => 0, ∅⟩

def gueltig (s : Zustand I) :=
  ∀ i, s.w i ≤ 4 ∧ (i ∈ s.leitet → 1 ≤ s.w i) ∧ (2 ≤ s.w i → i ∈ s.leitet)

def gewicht (s : Zustand I) (X : Finset I) (i : I) :=
  if i ∈ X then min 4 (s.w i + 1) else s.w i - 1

def kopie (s : Zustand I) (X : Finset I) : Zustand I :=
  let w := gewicht s X
  ⟨w, univ.filter fun i => 2 ≤ w i ∨
    (1 ≤ w i ∧ ((¬ ∃ j, 2 ≤ s.w j) ∨ i ∈ s.leitet))⟩

def schritt (s : Zustand I) : Option (Finset I) → Zustand I
  | none => s
  | some X => kopie s X

theorem schalter (s : Zustand I) (X : Finset I) (i : I) :
    i ∈ (kopie s X).leitet ↔ 2 ≤ (kopie s X).w i ∨
      (1 ≤ (kopie s X).w i ∧ ((¬ ∃ j, 2 ≤ s.w j) ∨ i ∈ s.leitet)) := by
  rw [kopie]
  dsimp only
  rw [mem_filter, and_iff_right (mem_univ i)]

theorem erhaltung (s : Zustand I) (hs : gueltig s) (X : Finset I) :
    gueltig (kopie s X) := by
  intro i
  have h := (hs i).1
  rw [schalter]
  simp only [kopie, gewicht]
  split <;> omega

/-- Gewicht eins kann stumm oder leitend sein. Ein Treffer schaltet
in beiden Fällen ein, ein fehlendes Muster löscht den Kontakt.
Der zellweite Schalter kann keines der beiden Ergebnisse verhindern. -/
theorem bestaetigung (s : Zustand I) (X : Finset I) (i : I) (h : s.w i = 1) :
    (kopie s X).w i = (if i ∈ X then 2 else 0) ∧
      (i ∈ (kopie s X).leitet ↔ i ∈ X) := by
  rw [schalter]
  by_cases hi : i ∈ X <;> simp [kopie, gewicht, h, hi]

omit [Fintype I] in
/-- Die Auslese erfolgt vor der Plastizität. Bei leerem
Änderungsmuster und eigener Kopie bleibt der lokale Impuls aus. -/
theorem leerer_antrieb (L : Finset I) :
    let d := ((∅ : Finset I).card : ℤ) - 16 * (((∅ : Finset I) ∆ L).card : ℤ) - 128
    d = -16 * (L.card : ℤ) - 128 ∧ d < 8 := by
  simp [Finset.symmDiff_def]
  omega

def wieder (X : Finset I) (s : Zustand I) : ℕ → Zustand I
  | 0 => s
  | k+1 => kopie (wieder X s k) X

theorem weiter (X : Finset I) (s : Zustand I) (k : ℕ) :
    wieder X (kopie s X) k = wieder X s (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wieder, ih, ← wieder]

/-- In einem Lauf mit beliebig vielen passiven Zwischenfenstern
zählen nur die leeren Kopien mit Lernfreigabe. -/
theorem zwischenfenster (s : Zustand I) (xs : List (Option (Finset I)))
    (h : ∀ x ∈ xs, x = none ∨ x = some ∅) :
    xs.foldl schritt s = wieder ∅ s (xs.filterMap id).length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have rest := fun y hy => h y (List.mem_cons_of_mem x hy)
    rcases h x (List.mem_cons_self ..) with rfl | rfl
    · simpa only [List.foldl_cons, schritt, List.filterMap_cons_none (show
        id (none : Option (Finset I)) = none from rfl)] using ih s rest
    · simp [schritt, ih _ rest, weiter]

theorem zaehler (s : Zustand I) (k : ℕ) (i : I) :
    (wieder ∅ s k).w i = s.w i - k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wieder]
    simp [kopie, gewicht, ih, Nat.sub_sub]

theorem invariant (s : Zustand I) (hs : gueltig s) (k : ℕ) :
    gueltig (wieder ∅ s k) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact erhaltung _ ih _

private theorem einmal (s : Zustand I) (hs : gueltig s) (i : I) :
    i ∈ (kopie s ∅).leitet ↔ 2 ≤ s.w i := by
  rw [schalter]
  have he : (kopie s ∅).w i = s.w i - 1 := by simp [kopie, gewicht]
  rw [he]
  constructor
  · rintro (h | ⟨h, _⟩) <;> omega
  · exact fun h => Or.inr ⟨by omega, Or.inr ((hs i).2.2 h)⟩

theorem leitung (s : Zustand I) (hs : gueltig s) (k : ℕ) (i : I) :
    i ∈ (wieder ∅ s k).leitet ↔ i ∈ s.leitet ∧ k < s.w i := by
  cases k with
  | zero => exact ⟨fun h => ⟨h, (hs i).2.1 h⟩, And.left⟩
  | succ k =>
    rw [wieder, einmal _ (invariant s hs k), zaehler]
    exact ⟨fun h => ⟨(hs i).2.2 (by omega), by omega⟩, fun h => by omega⟩

theorem abbau (s : Zustand I) (hs : gueltig s) (k l : ℕ) (h : k ≤ l) :
    (∀ i, (wieder ∅ s l).w i ≤ (wieder ∅ s k).w i) ∧
      (wieder ∅ s l).leitet ⊆ (wieder ∅ s k).leitet := by
  constructor
  · intro i
    rw [zaehler, zaehler]
    omega
  · intro i hi
    obtain ⟨ha, hb⟩ := (leitung s hs l i).mp hi
    exact (leitung s hs k i).mpr ⟨ha, h.trans_lt hb⟩

theorem vier (s : Zustand I) (hs : gueltig s) (k : ℕ) (hk : 4 ≤ k) :
    wieder ∅ s k = start := by
  ext i
  · rw [zaehler]
    exact Nat.sub_eq_zero_of_le ((hs i).1.trans hk)
  · have h := (hs i).1.trans hk
    rw [leitung s hs]
    simp [start, not_lt.mpr h]

theorem scharf (s : Zustand I) (hs : gueltig s) (i : I) (h : s.w i = 4) :
    (wieder ∅ s 3).w i = 1 ∧ i ∈ (wieder ∅ s 3).leitet := by
  rw [zaehler, leitung s hs]
  exact ⟨by omega, (hs i).2.2 (by omega), by omega⟩

section Vorlage

/-- Nachträgliche Auslese einer festen Vorlage X ohne Tastenkopie. -/
def probe (L X : Finset I) : ℤ := (X.card : ℤ) - 16 * ((X ∆ L).card : ℤ)
def entfernt (s : Zustand I) (k : ℕ) := s.leitet.filter fun i => s.w i ≤ k

omit [Fintype I] in
private theorem schnitt (L X : Finset I) :
    probe L X = 32 * ((L ∩ X).card : ℤ) - 16 * L.card - 15 * X.card := by
  have hd : Disjoint (X \ L) (L \ X) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have hl := card_inter_add_card_sdiff L X
  have hx := card_inter_add_card_sdiff X L
  rw [inter_comm X L] at hx
  rw [probe, Finset.symmDiff_def, card_union_of_disjoint hd]
  omega

/-- Jeder entfallene passende Kontakt kostet 16 Einheiten, jeder
entfallene unpassende bringt 16 hinzu. Die Schwelle betrifft nur
diese Zelle. Für die eindeutige Erkennung sind auch die Antworten
der anderen Zellen relevant. -/
theorem antwort (s : Zustand I) (hs : gueltig s) (k : ℕ) (X : Finset I) :
    let vorher := probe s.leitet X
    let nachher := probe (wieder ∅ s k).leitet X
    let E := entfernt s k
    let verlust := 16 * (((E ∩ X).card : ℤ) - (E \ X).card)
    nachher = vorher - verlust ∧
      ((8 ≤ vorher ∧ nachher < 8) ↔ 8 ≤ vorher ∧ vorher - 7 ≤ verlust) := by
  have hd : Disjoint (wieder ∅ s k).leitet (entfernt s k) := by
    apply disjoint_left.mpr
    intro i hi he
    exact ((leitung s hs k i).mp hi).2.not_ge (mem_filter.mp he).2
  have hu : s.leitet = (wieder ∅ s k).leitet ∪ entfernt s k := by
    ext i
    rw [mem_union, leitung s hs, entfernt, mem_filter]
    by_cases h : k < s.w i
    · simp [h]
    · simp [h, le_of_not_gt h]
  have hi : Disjoint ((wieder ∅ s k).leitet ∩ X) (entfernt s k ∩ X) :=
    hd.mono inter_subset_left inter_subset_left
  have := card_inter_add_card_sdiff (entfernt s k) X
  dsimp only
  rw [hu, schnitt, schnitt, union_inter_distrib_right, card_union_of_disjoint hi,
    card_union_of_disjoint hd]
  omega

end Vorlage

private theorem von_null (X : Finset I) (n : ℕ) (i : I) :
    (wieder X start n).w i = if i ∈ X then min 4 n else 0 := by
  induction n with
  | zero => simp [wieder, start]
  | succ n ih =>
    change gewicht (wieder X start n) X i = _
    rw [gewicht, ih]
    split <;> omega

/-- Nach vollständigem Abbau leitet schon das erste erneut mit
eigener Kopie beobachtete Muster. Das Gewicht steigt bis auf vier. -/
theorem wiederaufbau (s : Zustand I) (hs : gueltig s) (k : ℕ) (hk : 4 ≤ k)
    (X : Finset I) (n : ℕ) :
    let neu := wieder X (wieder ∅ s k) (n+1)
    neu.leitet = X ∧ ∀ i, neu.w i = if i ∈ X then min 4 (n+1) else 0 := by
  rw [vier s hs k hk]
  refine ⟨?_, von_null X (n+1)⟩
  ext i
  change i ∈ (kopie (wieder X start n) X).leitet ↔ _
  rw [schalter]
  have hw := von_null X (n+1) i
  rw [wieder] at hw
  rw [hw]
  by_cases hi : i ∈ X
  · cases n with
    | zero => simp [hi, wieder, start]
    | succ n =>
      exact ⟨fun _ => hi, fun _ => Or.inl (by rw [ite_eq_left hi]; omega)⟩
  · simp [hi]

/-- Zuerst wird Kontakt 0 gesättigt, danach tritt erstmals nur 1
auf. Eine leere Kopie vor der nächsten Bestätigung hält Kontakt 1
einen weiteren Treffer lang stumm. Es handelt sich um einen
rechnerischen Vergleich bei vorgegebenen Bildwechseln. -/
theorem verzoegerung :
    let A : Finset (Fin 2) := {0}
    let B : Finset (Fin 2) := {1}
    let s := kopie (wieder A start 4) B
    s.w 1 = 1 ∧ 1 ∉ s.leitet ∧
      1 ∈ (kopie s B).leitet ∧ 1 ∉ (kopie (kopie s ∅) B).leitet ∧
      1 ∈ (wieder B (kopie s ∅) 2).leitet := by
  decide +kernel

section Beobachtung

variable {Bild Taste Speicher : Type}

/-- Der Zwischenzustand und das externe Protokoll bleiben privat.
Das Netz erhält nur die beobachteten Randbilder und die eigene
Taste. Alle anderen Eingänge sind als identisch vorausgesetzt. -/
structure Ereignis (Bild Taste : Type) where
  vorher : Bild
  zwischen : Bild
  nachher : Bild
  eigene : Taste
  ruecktaste : Bool

def sichtbar (e : Ereignis Bild Taste) := (e.vorher, e.nachher, e.eigene)

/-- Auch der vollständige deterministische Speicherverlauf ab dem
gleichen Anfang bleibt bei gleichem Vorlauf und gleichem Nachlauf
identisch. Die Speichergröße ist beliebig. Ein weiteres abweichendes
Bild oder ein anderer Sensor könnte die beiden Fälle unterscheiden. -/
theorem ununterscheidbar (leer buchstabe : Bild) (taste : Taste)
    (f : Speicher → Bild × Bild × Taste → Speicher) (anfang : Speicher)
    (vor nach : List (Bild × Bild × Taste)) :
    let a : Ereignis Bild Taste := ⟨leer, buchstabe, leer, taste, true⟩
    let b : Ereignis Bild Taste := ⟨leer, leer, leer, taste, false⟩
    let spur := fun e => (vor ++ [sichtbar e] ++ nach).scanl f anfang
    sichtbar a = sichtbar b ∧ spur a = spur b ∧
      ¬ ∃ urteil : List Speicher → Bool,
        urteil (spur a) = a.ruecktaste ∧ urteil (spur b) = b.ruecktaste := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨urteil, ha, hb⟩
  exact Bool.noConfusion (show true = false from ha.symm.trans hb)

end Beobachtung
end Research.SensoryInterference
