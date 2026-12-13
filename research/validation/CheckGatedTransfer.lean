import Mathlib

/-!
H242. Zwei Läufe verwenden dieselbe deterministische Zustandsfunktion.
Der Start umfasst auch ausstehende Impulse und etwaige Zufallszustände.
Die Umgebungsfolge enthält je Wahl das Sensorbild und die bereits
eingegangene Handlungskopie. Für einen Vergleich sind das die jeweils
tatsächlichen Folgen. Nach abweichenden Wahlen können sie verschieden sein.

Die Zusatzbahn kann den gemeinsamen Prozess ausschließlich über das
Relais und die Hemmung beeinflussen. Sie darf intern weiter rechnen,
wenn sie abgeklemmt ist. Der Beweis setzt diese Trennung voraus.
Er zertifiziert weder die Implementierung noch die aufgezeichneten Bilder.
-/
namespace Research.GatedTransfer

structure Signal (I : Type) where
  erregung : I → Bool
  hemmung : Bool

variable {I S B K A : Type}

def still : Signal I := ⟨fun _ => false, false⟩

/-- Getrennte Vereinigung der Erregungen und der hemmenden Bahn. -/
def vereinige (g z : Signal I) : Signal I :=
  ⟨fun i => g.erregung i || z.erregung i, g.hemmung || z.hemmung⟩

theorem stille (g : Signal I) : vereinige g still = g := by
  simp [vereinige, still]

/-- Eine zusätzliche Meldung auf einer bereits aktiven Bahn kann
ohne Änderung des tatsächlich übertragenen Signals bleiben. -/
theorem doppelt (g : Signal I) : vereinige g g = g := by
  simp [vereinige]

structure Modell (S B K I A : Type) where
  grund : S → B → K → Signal I
  schritt : S → B → K → Signal I → S × A

structure Lauf (S B K I : Type) where
  start : S
  bild : ℕ → B
  kopie : ℕ → K
  zusatz : ℕ → Signal I
  verbunden : Bool

variable (m : Modell S B K I A) (u v : Lauf S B K I)

def empfang (s : S) (t : ℕ) : Signal I :=
  let g := m.grund s (u.bild t) (u.kopie t)
  if u.verbunden then vereinige g (u.zusatz t) else g

/-- Zustand unmittelbar vor Wahl t. -/
def stand : ℕ → S
  | 0 => u.start
  | t + 1 => (m.schritt (stand t) (u.bild t) (u.kopie t) (empfang m u (stand t) t)).1

def uebertragen (t : ℕ) := empfang m u (stand m u t) t

def ausgang (t : ℕ) :=
  m.schritt (stand m u t) (u.bild t) (u.kopie t) (uebertragen m u t)

def wahl (t : ℕ) := (ausgang m u t).2

def gleicheUmwelt (n : ℕ) :=
  ∀ t < n, u.bild t = v.bild t ∧ u.kopie t = v.kopie t

/-- Für gleiche Zustände und Außenfolgen genügt die Gleichheit der
wirklich übertragenen Signale. Diese kann vom Zustand abhängen. -/
theorem gleichlauf (n : ℕ) (start : u.start = v.start) (aussen : gleicheUmwelt u v n)
    (signal : ∀ t < n, stand m u t = stand m v t →
      uebertragen m u t = uebertragen m v t) :
    stand m u n = stand m v n ∧ ∀ t < n, wahl m u t = wahl m v t := by
  induction n with
  | zero => exact ⟨start, fun t ht => by omega⟩
  | succ n ih =>
    obtain ⟨s, w⟩ := ih (fun t ht => aussen t (by omega)) (fun t ht => signal t (by omega))
    obtain ⟨b, k⟩ := aussen n (by omega)
    have h : ausgang m u n = ausgang m v n := by
      unfold ausgang
      rw [s, b, k, signal n (by omega) s]
    refine ⟨congrArg Prod.fst h, ?_⟩
    intro t ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt | rfl
    · exact w t lt
    · exact congrArg Prod.snd h

/-- Der Vergleich schließt die Eingänge der betrachteten Wahl ein.
Ein Unterschied kann aus einem früheren Takt nachwirken. -/
theorem notwendiger_unterschied (t : ℕ) (start : u.start = v.start)
    (aussen : gleicheUmwelt u v (t + 1)) (h : wahl m u t ≠ wahl m v t) :
    ∃ i ≤ t, uebertragen m u i ≠ uebertragen m v i := by
  by_contra! gleich
  exact h ((gleichlauf m u v (t + 1) start aussen
    (fun i hi _ => gleich i (by omega))).2 t (by omega))

theorem gleiche_wahl (t : ℕ) (start : u.start = v.start)
    (aussen : gleicheUmwelt u v (t + 1))
    (signal : ∀ i ≤ t, uebertragen m u i = uebertragen m v i) :
    wahl m u t = wahl m v t :=
  (gleichlauf m u v (t + 1) start aussen
    (fun i hi _ => signal i (by omega))).2 t (by omega)

/-- Wenn alle früheren Übertragungen gleich waren, muss bei einer
abweichenden Wahl die Übertragung im aktuellen Fenster abweichen. -/
theorem unterschied_im_fenster (t : ℕ) (start : u.start = v.start)
    (aussen : gleicheUmwelt u v (t + 1))
    (frueher : ∀ i < t, uebertragen m u i = uebertragen m v i)
    (h : wahl m u t ≠ wahl m v t) :
    uebertragen m u t ≠ uebertragen m v t := by
  obtain ⟨i, hi, diff⟩ := notwendiger_unterschied m u v t start aussen h
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · exact (diff (frueher i lt)).elim
  · exact diff

/-- Die erste Frage erscheint im Fenster n. Bis dahin schweigt die
angeschlossene Zusatzbahn vollständig. Die abgetrennte darf beliebige
Rohmeldungen erzeugen. Auch der Zustand beim Fragenwechsel ist gleich. -/
theorem vor_frage (n : ℕ) (start : u.start = v.start) (aussen : gleicheUmwelt u v n)
    (aus : u.verbunden = false) (ein : v.verbunden = true)
    (ruhe : ∀ t < n, v.zusatz t = still) :
    stand m u n = stand m v n ∧ ∀ t < n, wahl m u t = wahl m v t := by
  apply gleichlauf m u v n start aussen
  intro t ht s
  obtain ⟨b, k⟩ := aussen t ht
  simp [uebertragen, empfang, aus, ein, ruhe t ht, stille, s, b, k]

section Grenzen

/-- Eine um ein Fenster verzögerte Antwort genügt als Gegenbeispiel
gegen eine Zuschreibung allein an den Strom der abweichenden Wahl. -/
def verzoegert : Modell Bool Unit Unit Unit Bool where
  grund := fun _ _ _ => still
  schritt := fun s _ _ z => (z.erregung (), s)

def impuls (ein : Bool) : Lauf Bool Unit Unit Unit where
  start := false
  bild := fun _ => ()
  kopie := fun _ => ()
  zusatz := fun t => ⟨fun _ => decide (t = 0), false⟩
  verbunden := ein

theorem nachwirkung :
    gleicheUmwelt (impuls false) (impuls true) 2 ∧
    wahl verzoegert (impuls false) 0 = wahl verzoegert (impuls true) 0 ∧
    uebertragen verzoegert (impuls false) 1 = uebertragen verzoegert (impuls true) 1 ∧
    wahl verzoegert (impuls false) 1 ≠ wahl verzoegert (impuls true) 1 :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, by decide⟩

/-- Das endliche Gegenmodell hat vier unterscheidbare Anfangsbilder
und drei Endstücke. Nur das dritte Endstück ist im Test neu. -/
inductive Endung where
  | arch | bell | blue

inductive Frage where
  | vorlage | umformuliert

abbrev Name := Fin 4 × Endung

/-- Beide Formulierungen verlangen dieselbe Antwort. -/
def soll (_ : Frage) (x : Name) : Option (Fin 4) := some x.1

/-- Ein Modell reagiert ausschließlich auf das vertraute Fragebild
und die gelernte Zuordnung der vier Anfänge. Es ignoriert das Ende. -/
def bildregel (tafel : Fin 4 → Fin 4) : Frage → Name → Option (Fin 4)
  | .vorlage, x => some (tafel x.1)
  | .umformuliert, _ => none

/-- Selbst vollständige Übereinstimmung bei allen acht Lehrnamen und
allen vier neuen Namen unter derselben Frage lässt offen, ob die
Übertragung auf eine bedeutungsgleiche Frage gelingt. -/
theorem vier_neue_namen (tafel : Fin 4 → Fin 4)
    (kurs : ∀ i e, e ≠ .blue →
      bildregel tafel .vorlage (i, e) = soll .vorlage (i, e)) :
    (∀ i, bildregel tafel .vorlage (i, .blue) = soll .vorlage (i, .blue)) ∧
    (∀ i, bildregel tafel .umformuliert (i, .blue) ≠ soll .umformuliert (i, .blue)) := by
  exact ⟨fun i => kurs i .arch (by simp), fun i => by simp [bildregel, soll]⟩

theorem moegliche_tafel :
    ∃ tafel : Fin 4 → Fin 4, ∀ i e, e ≠ .blue →
      bildregel tafel .vorlage (i, e) = soll .vorlage (i, e) :=
  ⟨id, fun _ _ _ => rfl⟩

end Grenzen
end Research.GatedTransfer
