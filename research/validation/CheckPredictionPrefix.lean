import Mathlib

/-!
H218. Ein Netzschritt erhält den eigenen Zustand, ein Bild und die
vorherige tatsächlich ausgeführte Taste. Keine Taste steht für eine
Pause. Der Anfangszustand enthält auch alle für einen deterministischen
Ablauf benötigten Zufallszustände und Uhren.

Die Aufnahme ist eine Folge äußerer Bilder. Der Referenzverlauf der
Umwelt dient ausschließlich dem Vergleich. Die Solltaste geht weder
in den Netzschritt noch in dessen Kopie ein. Die Bildgleichheit mit
diesem Referenzverlauf muss bis zum jeweiligen Fenster belegt sein.
-/
namespace Research.PredictionPrefix

abbrev Netz (S B K : Type) := S → B → Option K → S × Option K

structure Umwelt (W B K : Type) where
  bild : W → B
  weiter : W → Option K → W

section Verlauf

variable {S B K W : Type}
variable (f : Netz S B K) (u : Umwelt W B K) (s : S) (w : W)
variable (bilder : ℕ → B) (soll : ℕ → Option K)

/-- In der Vorschau entwickelt sich der Netzzustand. Ein möglicher
Tastenvorschlag wird verworfen. Die erste freie Wahl erhält wieder
das Anfangsbild und keine Kopie. -/
def vorschau (b : B) : S × Option K := ((f s b none).1,none)

def auslesen (z : S × Option K) (b : B) := f z.1 b z.2

/-- Zustand und Kopie unmittelbar vor der freien Wahl n. Die
Fortsetzung über einen Abbruch hinaus ist rein mathematisch. -/
def offen : ℕ → S × Option K
  | 0 => vorschau f s (bilder 0)
  | n+1 => auslesen f (offen n) (bilder n)

def wahl (n : ℕ) := (auslesen f (offen f s bilder n) (bilder n)).2

theorem kopie (n : ℕ) : (offen f s bilder (n+1)).2 = wahl f s bilder n := rfl

/-- Die Referenzumwelt folgt den Tasten der früheren Vorführung. -/
def referenz : ℕ → W
  | 0 => w
  | n+1 => u.weiter (referenz n) (soll n)

/-- Im geschlossenen Lauf bestimmt dagegen die eigene Wahl den
Übergang der Umwelt. Die gesperrte Vorschau lässt ihr Bild stehen. -/
def gast : ℕ → (S × Option K) × W
  | 0 => (vorschau f s (u.bild w),w)
  | n+1 =>
    let vorher := gast n
    let neu := auslesen f vorher.1 (u.bild vorher.2)
    (neu,u.weiter vorher.2 neu.2)

def gastwahl (n : ℕ) :=
  let vorher := gast f u s w n
  (auslesen f vorher.1 (u.bild vorher.2)).2

/-- H218 darf ein weiteres Fenster betrachten, solange alle
früheren freien Ausgaben mit der Vorführung übereinstimmten. -/
def bis (n : ℕ) := ∀ i < n, wahl f s bilder i = soll i

def bildtreu (n : ℕ) :=
  ∀ i ≤ n, bilder i = u.bild (referenz u w soll i)

theorem zustand (n : ℕ) (hb : bildtreu u w bilder soll n) (ht : bis f s bilder soll n) :
    gast f u s w n = (offen f s bilder n,referenz u w soll n) := by
  induction n with
  | zero =>
    have h := hb 0 le_rfl
    rw [referenz] at h
    rw [gast, offen, referenz, h]
  | succ n ih =>
    have e := ih (fun i hi => hb i (by omega)) (fun i hi => ht i (by omega))
    have gleich := ht n (by omega)
    rw [gast, e, offen, referenz]
    dsimp only
    rw [← hb n (by omega), ← gleich]
    rfl

/-- Die Eingabe des letzten betrachteten Fensters hängt nur von
früheren Ausgaben ab. Die Wahl im Fenster selbst darf abweichen. -/
theorem einschliesslich (n : ℕ) (hb : bildtreu u w bilder soll n)
    (ht : bis f s bilder soll n) (i : ℕ) (hi : i ≤ n) :
    gastwahl f u s w i = wahl f s bilder i := by
  have e := zustand f u s w bilder soll i
    (fun j hj => hb j (hj.trans hi)) (fun j hj => ht j (hj.trans_le hi))
  simp only [gastwahl, e, wahl, hb i hi]

theorem erste_abweichung (n : ℕ) (hb : bildtreu u w bilder soll n)
    (ht : bis f s bilder soll n) (falsch : wahl f s bilder n ≠ soll n) :
    (∀ i < n, gastwahl f u s w i = soll i) ∧
    gastwahl f u s w n = wahl f s bilder n ∧
    gastwahl f u s w n ≠ soll n ∧ ¬ bis f s bilder soll (n+1) := by
  have e := einschliesslich f u s w bilder soll n hb ht
  exact ⟨fun i hi => (e i hi.le).trans (ht i hi), e n le_rfl,
    fun h => falsch ((e n le_rfl).symm.trans h), fun h => falsch (h n (by omega))⟩

/-- Nach einer vollständig getroffenen Folge bis einschließlich
Enter darf noch das erste Bild danach auf einen Zusatzanschlag
geprüft werden. Spätere Ruhe folgt aus dieser Prüfung nicht. -/
theorem nach_enter (n : ℕ) (enter : K) (hr : soll n = some enter)
    (hb : bildtreu u w bilder soll (n+1)) (ht : bis f s bilder soll (n+1)) :
    (gast f u s w (n+1)).1.2 = some enter ∧
      gastwahl f u s w (n+1) = wahl f s bilder (n+1) := by
  refine ⟨?_,einschliesslich f u s w bilder soll _ hb ht _ le_rfl⟩
  rw [zustand f u s w bilder soll _ hb ht]
  exact (ht n (by omega)).trans hr

end Verlauf

section Grenze

/-- Das nächste Bild zeigt die zuletzt ausgeführte Taste. Das Netz
wählt das Gegenteil des aktuellen Bildes. Die Vorschau bleibt gesperrt. -/
def anzeige : Umwelt Bool Bool Bool := ⟨id, fun _ k => k.getD false⟩
def gegenteil : Netz Unit Bool Bool := fun _ b _ => ((), some (!b))
def vorlage : ℕ → Option Bool := fun _ => some false
def band : ℕ → Bool := fun _ => false

/-- Die Aufnahme stimmt sogar mit der gesamten Referenz überein.
Der erste abweichende Anschlag ändert das nächste Gastbild. Trotz
gleicher Eigenkopie unterscheidet sich bereits die nächste Wahl. -/
theorem gegenbeispiel :
    (∀ n, bildtreu anzeige false band vorlage n) ∧
    gastwahl gegenteil anzeige () false 0 = wahl gegenteil () band 0 ∧
    wahl gegenteil () band 0 ≠ vorlage 0 ∧
    (gast gegenteil anzeige () false 1).1 = offen gegenteil () band 1 ∧
    anzeige.bild (gast gegenteil anzeige () false 1).2 ≠ band 1 ∧
    gastwahl gegenteil anzeige () false 1 ≠ wahl gegenteil () band 1 := by
  constructor
  · intro _ i _
    cases i <;> rfl
  · decide

end Grenze

section Vorhersage
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- n bekannte Eingänge und e i erregende Kontakte. Auch bei großer
Toleranz muss mindestens ein erregender Kontakt vorliegen. -/
def impuls (n : ℕ) (e : I → ℕ) (t : ℕ) :=
  univ.filter fun i => 0 < e i ∧ n - e i ≤ t

omit [DecidableEq I] in
theorem streng (n : ℕ) (e : I → ℕ) (i : I) (h : e i ≤ n) :
    i ∈ impuls n e 0 ↔ 0 < n ∧ e i = n := by
  simp [impuls]
  omega

omit [DecidableEq I] in
theorem monoton (n : ℕ) (e : I → ℕ) (a b : ℕ) (h : a ≤ b) :
    impuls n e a ⊆ impuls n e b := by
  intro i hi
  simp only [impuls, mem_filter, mem_univ, true_and] at hi ⊢
  exact ⟨hi.1,hi.2.trans h⟩

theorem weiterleitung (lokal : Finset I) (n : ℕ) (e : I → ℕ) :
    lokal ⊆ lokal ∪ impuls n e 0 ∧
      lokal ∪ impuls n e 0 ⊆ lokal ∪ impuls n e 8 :=
  ⟨subset_union_left,union_subset_union Subset.rfl (monoton n e 0 8 (by decide))⟩

/-- Abstraktes Beispiel für zwei konkurrierende Motorbahnen.
Die Impulszahlen entscheiden schon vor den weiteren Rangkriterien.
Diese Zahlen sind keine Messung und kein Modell der Kerndynamik. -/
def erregend (i : Bool) : ℕ := if i then 2 else 10
def impulse (t : ℕ) (i : Bool) : ℕ :=
  if i ∈ impuls 10 erregend t then (if i then 3 else 2) else 1

theorem konkurrenz :
    impuls 10 erregend 0 = {false} ∧ impuls 10 erregend 8 = {false,true} ∧
    (∀ i, impulse 0 i ≤ impulse 8 i) ∧
    impulse 0 true < impulse 0 false ∧ impulse 8 false < impulse 8 true := by
  decide

end Vorhersage
end Research.PredictionPrefix
