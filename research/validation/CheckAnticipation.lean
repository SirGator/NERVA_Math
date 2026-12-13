import Mathlib

/-!
H216. Eine lokale Eingangskennung besteht aus einem Ort und einem
binären 8×8-Feld. Beim Pooling ist der Ort immer null. Das Modell
beginnt bei den Mengen der Kennungen, die anticipate.py aus den
Bildern gewinnt. Mehrfaches Auftreten derselben Kennung im selben
Bild zählt einmal. Der zweite Teil eines Lernpaars ist die Menge der
visuell aktiven Wirkungszellen aus dem folgenden Bild.

Die folgenden Sätze gelten unabhängig vom konkreten Merkmalsraum.
Sie betreffen Vorhersagen bei festgehaltenen Bildern und keine
eigenständigen Handlungen im Gast.
-/
namespace Research.Anticipation
open Finset

abbrev Kennung := ℕ × (Fin 8 → Fin 8 → Bool)
abbrev Paar (I K : Type) := Finset I × Finset K

variable {I K : Type}

/-- Die erste Wirkung hat keinen Vorgänger. Die Folge bleibt über
die Grenzen der Vorführungen hinweg zusammenhängend. -/
def verzoegert (bilder : List (Paar I K)) : List (Paar I K) :=
  bilder.zipWith (fun a b => (a.1,b.2)) bilder.tail

theorem uebergang (a b : Paar I K) (xs : List (Paar I K)) :
    verzoegert (a :: b :: xs) = (a.1,b.2) :: verzoegert (b :: xs) := rfl

theorem anzahl (xs : List (Paar I K)) : (verzoegert xs).length = xs.length - 1 := by
  simp [verzoegert]

def zaehlen {E : Type} (f : E → Bool) (xs : List E) (start : ℕ := 0) : ℕ :=
  xs.foldl (fun n x => if f x then min 2 (n+1) else n) start

theorem saettigung {E : Type} (f : E → Bool) (xs : List E) (start : ℕ) (h : start ≤ 2) :
    zaehlen f xs start = min 2 (start + xs.countP f) := by
  induction xs generalizing start with
  | nil => simp [zaehlen, min_eq_right h]
  | cons x xs ih =>
    change zaehlen f xs (if f x then min 2 (start+1) else start) = _
    rw [ih _ (by split <;> omega), List.countP_cons]
    split <;> omega

variable [DecidableEq I] [DecidableEq K]

def gesehen (xs : List (Paar I K)) (j : I) :=
  zaehlen (fun x : Paar I K => decide (j ∈ x.1)) xs

def kontakt (xs : List (Paar I K)) (j : I) (p : K) :=
  zaehlen (fun x : Paar I K => decide (j ∈ x.1 ∧ p ∈ x.2)) xs

theorem grenzen (xs : List (Paar I K)) (j : I) (p : K) :
    kontakt xs j p ≤ gesehen xs j ∧ gesehen xs j ≤ 2 := by
  simp only [gesehen, kontakt, saettigung _ _ 0 (by decide), zero_add]
  refine ⟨min_le_min_left _ (List.countP_mono_left ?_), min_le_left _ _⟩
  intro x _ h
  exact decide_eq_true (of_decide_eq_true h).1

theorem reihenfolge (xs ys : List (Paar I K)) (h : xs.Perm ys) (j : I) (p : K) :
    gesehen xs j = gesehen ys j ∧ kontakt xs j p = kontakt ys j p := by
  simp [gesehen, kontakt, saettigung _ _ 0 (by decide), h.countP_eq]

def bekannt (xs : List (Paar I K)) (X : Finset I) : Finset I :=
  X.filter fun j => 2 ≤ gesehen xs j

def erregend (xs : List (Paar I K)) (X : Finset I) (p : K) : Finset I :=
  (bekannt xs X).filter fun j => 2 ≤ kontakt xs j p

def luecke (xs : List (Paar I K)) (X : Finset I) (p : K) : ℕ :=
  (bekannt xs X).card - (erregend xs X p).card

/-- Jeder wirksame Eingang liefert entweder einen erregenden
Kontakt oder genau einen Beitrag zur Lücke. -/
theorem hemmung (xs : List (Paar I K)) (X : Finset I) (p : K) :
    luecke xs X p = ((bekannt xs X).filter fun j => kontakt xs j p < 2).card := by
  have sub : erregend xs X p ⊆ bekannt xs X := filter_subset _ _
  have e : bekannt xs X \ erregend xs X p =
      (bekannt xs X).filter fun j => kontakt xs j p < 2 := by
    ext j
    by_cases h : j ∈ bekannt xs X <;> simp [erregend, h]
  rw [luecke, ← card_sdiff_of_subset sub, e]

variable [Fintype K]

/-- Die aktive H216-Regel entspricht der Toleranz null. Größere
Toleranzen dienen nur der nachträglichen Abstandsprüfung. -/
def antwort (xs : List (Paar I K)) (X : Finset I) (t : ℕ) : Finset K :=
  univ.filter fun p => (bekannt xs X).Nonempty ∧ luecke xs X p ≤ t

theorem schnitt (xs : List (Paar I K)) (X : Finset I) (p : K) :
    p ∈ antwort xs X 0 ↔
      (bekannt xs X).Nonempty ∧ ∀ j ∈ bekannt xs X, 2 ≤ kontakt xs j p := by
  simp only [antwort, mem_filter, mem_univ, true_and, hemmung, Nat.le_zero, card_eq_zero]
  rw [filter_eq_empty_iff]
  simp only [not_lt]

theorem unbekannt (xs : List (Paar I K)) (X : Finset I) (t : ℕ)
    (h : bekannt xs X = ∅) : antwort xs X t = ∅ := by
  simp [antwort, h]

def zweimal (xs : List (Paar I K)) (X : Finset I) (p : K) :=
  2 ≤ xs.countP (fun x => decide (X = x.1 ∧ p ∈ x.2))

omit [Fintype K] in
theorem bestaetigt (xs : List (Paar I K)) (X : Finset I) (p : K) (h : zweimal xs X p) :
    bekannt xs X = X ∧ ∀ j ∈ X, 2 ≤ kontakt xs j p := by
  have alle (j : I) (hj : j ∈ X) : 2 ≤ kontakt xs j p := by
    simp only [kontakt, saettigung _ _ 0 (by decide), zero_add]
    apply le_min le_rfl
    apply h.trans
    apply List.countP_mono_left
    intro x _ hx
    obtain ⟨eq,hp⟩ := of_decide_eq_true hx
    exact decide_eq_true ⟨eq ▸ hj,hp⟩
  exact ⟨filter_eq_self.mpr fun j hj => (alle j hj).trans (grenzen xs j p).1,alle⟩

theorem wiedererkannt (xs : List (Paar I K)) (X : Finset I) (p : K)
    (hx : X.Nonempty) (h : zweimal xs X p) : p ∈ antwort xs X 0 := by
  obtain ⟨e,alle⟩ := bestaetigt xs X p h
  rw [schnitt,e]
  exact ⟨hx,alle⟩

/-- Jeder fremden Zelle muss mindestens ein gemeinsamer Eingang
fehlen. Verschiedene Zellen können an verschiedenen Eingängen scheitern. -/
theorem eindeutig (xs : List (Paar I K)) (X : Finset I) (p : K)
    (hx : X.Nonempty) (h : zweimal xs X p) :
    antwort xs X 0 = {p} ↔ ∀ q, q ≠ p → ∃ j ∈ X, kontakt xs j q < 2 := by
  have e := (bestaetigt xs X p h).1
  constructor
  · intro eq q hq
    have fehlt : q ∉ antwort xs X 0 := by simp [eq,hq]
    rw [schnitt,e] at fehlt
    push Not at fehlt
    exact fehlt hx
  · intro fehlend
    ext q
    by_cases hq : q = p
    · subst q
      simp [wiedererkannt xs X p hx h]
    · obtain ⟨j,hj,hk⟩ := fehlend q hq
      simp only [schnitt, e, mem_singleton, hq, iff_false]
      exact fun ha => (not_le.mpr hk) (ha.2 j hj)

/-- Zwei Eingänge sagen einzeln eine fremde Wirkung voraus. Obwohl
sie zusammen nur mit der richtigen Wirkung vorkamen, feuern bei
gemeinsamer Vorlage beide Zellen. -/
def gemischt : List (Paar Bool Bool) :=
  [({false,true},{true}),({false,true},{true}),
   ({false},{false}),({false},{false}),({true},{false}),({true},{false})]

theorem mischung :
    zweimal gemischt {false,true} true ∧
    (∀ x ∈ gemischt, x.1 = {false,true} → false ∉ x.2) ∧
    antwort gemischt {false,true} 0 = {false,true} := by
  unfold zweimal
  decide

/-- Sind bereits alle Eingänge des Abfragebildes bekannt, kann
zusätzliche Erfahrung keine der aktuellen Antworten unterdrücken.
Die gesättigten Koinzidenzzähler werden nie wieder kleiner. -/
theorem dauerhaft (xs ys : List (Paar I K)) (X : Finset I) (hx : bekannt xs X = X) :
    antwort xs X 0 ⊆ antwort (xs ++ ys) X 0 := by
  intro p hp
  rw [schnitt, hx] at hp
  have bleibt (j : I) (hj : j ∈ X) : 2 ≤ kontakt (xs ++ ys) j p := by
    have h := hp.2 j hj
    simp only [kontakt, saettigung _ _ 0 (by decide), List.countP_append] at h ⊢
    omega
  have alle : bekannt (xs ++ ys) X = X :=
    filter_eq_self.mpr fun j hj => (bleibt j hj).trans (grenzen _ j p).1
  rw [schnitt, alle]
  exact ⟨hp.1,bleibt⟩

theorem mischung_bleibt (ys : List (Paar Bool Bool)) :
    false ∈ antwort (gemischt ++ ys) {false,true} 0 := by
  have h := (bestaetigt _ _ _ mischung.1).1
  apply dauerhaft _ _ _ h
  rw [mischung.2.2]
  simp

/-- Ein bisher unbekannter Teil des Bildes kann später erstmals
hemmend wirken. Dafür muss kein Koinzidenzzähler sinken. -/
theorem neue_hemmung :
    let vorher : List (Paar Bool Bool) := [({true},{true}),({true},{true})]
    let neu : List (Paar Bool Bool) := [({false},∅),({false},∅)]
    antwort vorher {true,false} 0 = {true} ∧
      antwort (vorher ++ neu) {true,false} 0 = ∅ := by
  decide

/-- Bei mindestens einem wirksamen Eingang ist die vollständige
Antwort genau dann richtig, wenn die Toleranz alle verlangten
Zellen zulässt und sämtliche übrigen ausschließt. -/
theorem abstand (xs : List (Paar I K)) (X : Finset I) (Y : Finset K) (t : ℕ)
    (hx : (bekannt xs X).Nonempty) :
    antwort xs X t = Y ↔ (∀ p ∈ Y, luecke xs X p ≤ t) ∧
      ∀ p ∉ Y, t < luecke xs X p := by
  constructor
  · intro h
    rw [← h]
    simp [antwort, hx]
  · rintro ⟨gut,fremd⟩
    ext p
    by_cases h : p ∈ Y
    · simp [antwort, hx, h, gut p h]
    · simp [antwort, hx, h, fremd p h]

/-- Über beliebig viele Abfragen mit derselben Toleranz genügen die
größte verlangte und die kleinste unerwünschte Lücke. Eine verlangte
Pause zählt sämtliche Zellen zur zweiten Gruppe. -/
theorem grenzen_der_toleranz (xs fragen : List (Paar I K)) (oben unten t : ℕ)
    (aktiv : ∀ q ∈ fragen, (bekannt xs q.1).Nonempty)
    (ziel : ∀ q ∈ fragen, ∀ p ∈ q.2, luecke xs q.1 p ≤ oben)
    (maximal : ∃ q ∈ fragen, ∃ p ∈ q.2, luecke xs q.1 p = oben)
    (fremd : ∀ q ∈ fragen, ∀ p ∉ q.2, unten ≤ luecke xs q.1 p)
    (minimal : ∃ q ∈ fragen, ∃ p ∉ q.2, luecke xs q.1 p = unten) :
    (∀ q ∈ fragen, antwort xs q.1 t = q.2) ↔ oben ≤ t ∧ t < unten := by
  constructor
  · intro alle
    obtain ⟨a,ha,i,hi,hu⟩ := maximal
    obtain ⟨b,hb,j,hj,hv⟩ := minimal
    rw [← hu, ← hv]
    exact ⟨((abstand _ _ _ _ (aktiv a ha)).mp (alle a ha)).1 i hi,
           ((abstand _ _ _ _ (aktiv b hb)).mp (alle b hb)).2 j hj⟩
  · rintro ⟨hu,hv⟩ q hq
    apply (abstand _ _ _ _ (aktiv q hq)).mpr
    exact ⟨fun p hp => (ziel q hq p hp).trans hu,
           fun p hp => lt_of_lt_of_le hv (fremd q hq p hp)⟩

/-!
Nachträgliche Rechnung zu H216. Für die verzögerte zweistufige
Auslese wurden in jedem Arm nach vier und acht Vorführungen an
48 Beispielbildern und sechs Prüfstarts dieselben Grenzen gemessen.
Je Abfragegruppe entfallen 34 Vergleiche auf verlangte Zellen und
1532 auf übrige Zellen. In allen Fällen war mindestens ein Eingang
wirksam. Diese Messzahlen sind externe Annahmen.

Mit Pooling liegen die beiden Grenzen bei 7 und 10. Bei festen
Feldern sind es 17 und 0. Bereits vor d in pwd haben dort die
Zielzelle und die unerwünschte Enter-Zelle beide Lücke null. Der
Bereich wurde anhand bekannter Prüfstarts bestimmt und ist kein
unabhängiger Nachweis für eine verbesserte Wiedererkennung.
-/
theorem messwerte (t : ℕ) :
    ((7 ≤ t ∧ t < 10) ↔ t = 7 ∨ t = 8 ∨ t = 9) ∧
    ¬ (17 ≤ t ∧ t < 0) ∧ ¬ (0 ≤ t ∧ t < 0) := by
  omega

end Research.Anticipation
