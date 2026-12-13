import Mathlib

/-!
H234. Vier Satzpaare. Jedes neue Ziel (Inhalt oder Pfad) folgt
je einmal auf beide zuvor gelösten Aufgaben. Die erste Achse der
Tabelle ist die vorige Ausgabe, die zweite das neue Ziel.

Die Antwort ist eine externe Klassifikation. some false und
some true stehen für eine vollständige, frisch erzielte Antwort
der jeweiligen Art. Alle übrigen Folgen zählen als none. Die
Klassifikation der Handlung muss vom geforderten Ziel unabhängig
sein. Erst der Vergleich mit diesem Ziel ergibt den Treffer.
-/
namespace Research.CrossedRequests
open Finset

abbrev Antwort := Option Bool
abbrev Paar := Bool → Bool → Antwort
abbrev Serie := Fin 4 → Paar

def punkt (a : Antwort) (z : Bool) : ℕ := if a = some z then 1 else 0
def zeile (p : Paar) (alt : Bool) :=
  punkt (p alt false) false + punkt (p alt true) true
def treffer (p : Paar) := zeile p false + zeile p true
def unabhaengig (p : Paar) := ∀ alt, p alt false = p alt true
def voll (p : Paar) := ∀ alt z, p alt z = some z
def einmal (p : Paar) := ∀ z, ∃ alt, p alt z = some z

theorem grenzen (p : Paar) (alt : Bool) :
    zeile p alt ≤ 2 ∧ (zeile p alt = 2 ↔ ∀ z, p alt z = some z) := by
  simp only [zeile,punkt,Bool.forall_bool]
  split_ifs <;> simp_all

theorem vier (p : Paar) :
    treffer p ≤ 4 ∧ (treffer p = 4 ↔ voll p) := by
  obtain ⟨hl,el⟩ := grenzen p false
  obtain ⟨hr,er⟩ := grenzen p true
  have eq : voll p ↔ zeile p false = 2 ∧ zeile p true = 2 := by
    rw [el,er,voll,Bool.forall_bool]
  rw [eq,treffer]
  omega

theorem ziel_fest (p : Paar) (alt : Bool) (h : p alt false = p alt true) :
    zeile p alt = if p alt true = none then 0 else 1 := by
  rw [zeile,h]
  cases p alt true with
  | none => rfl
  | some z => cases z <;> rfl

/-- Pro Satzpaar darf die festgelegte Regel beliebig vom
Vorgänger abhängen. Gleiche Wahl für beide Ziele bei demselben
Vorgänger erlaubt höchstens einen Treffer in dieser Zeile. -/
theorem zwei (p : Paar) (h : unabhaengig p) : treffer p ≤ 2 := by
  rw [treffer,ziel_fest p false (h false),ziel_fest p true (h true)]
  split_ifs <;> omega

/-- Bei gleicher Verteilung der Antworten für beide Ziele gilt
die analoge Grenze für die erwartete Trefferzahl. Zufällige
Einzelrealisierungen sind dadurch nicht punktweise beschränkt. -/
theorem erwartung (inhalt pfad : Bool → ℝ)
    (h : ∀ alt, inhalt alt + pfad alt ≤ 1) :
    inhalt false + pfad false + (inhalt true + pfad true) ≤ 2 := by
  linarith [h false,h true]

def wiederholen : Paar := fun alt _ => some alt
def wechseln : Paar := fun alt _ => some (!alt)

/-- Beide Vorgängerstrategien erfüllen jedes Ziel irgendwo.
Ein einmaliger Treffer je Ziel schließt diese Strategien nicht aus. -/
theorem einmal_reicht_nicht :
    (∀ p, voll p → einmal p) ∧
    unabhaengig wiederholen ∧ unabhaengig wechseln ∧
    einmal wiederholen ∧ einmal wechseln ∧
    treffer wiederholen = 2 ∧ treffer wechseln = 2 ∧
    ¬ voll wiederholen ∧ ¬ voll wechseln := by
  refine ⟨fun p h z => ⟨false,h false z⟩,?_⟩
  unfold unabhaengig einmal voll
  decide +kernel

/-- Diese Zahl erfasst die Vorgänger, nach denen beide neuen
Ziele getroffen wurden. Entsprechend werden Zeilen ohne Treffer
gezählt. Dabei ist jeder Vorgänger genau einmal vertreten. -/
def zeilenzahl (p : Paar) (n : ℕ) :=
  (if zeile p false = n then 1 else 0) + (if zeile p true = n then 1 else 0)

theorem bilanz (p : Paar) :
    treffer p + zeilenzahl p 0 = 2 + zeilenzahl p 2 := by
  have hl := (grenzen p false).1
  have hr := (grenzen p true).1
  unfold treffer zeilenzahl
  split_ifs <;> omega

/-- In der umgekehrten Betrachtung entspricht eine Zeile einem
festen Text mit beiden Vorgängern. Die Sollantwort richtet sich
dabei weiterhin nach dem Text. -/
def text (p : Paar) (z : Bool) :=
  punkt (p false z) z + punkt (p true z) z

def texte (p : Paar) (n : ℕ) :=
  (if text p false = n then 1 else 0) + (if text p true = n then 1 else 0)

theorem textbilanz (p : Paar) :
    treffer p + texte p 0 = 2 + texte p 2 := by
  have eq : treffer p = text p false + text p true := by
    unfold treffer text zeile
    omega
  have gr (z : Bool) : text p z ≤ 2 := by
    unfold text punkt
    split_ifs <;> omega
  have hl := gr false
  have hr := gr true
  rw [eq]
  unfold texte
  split_ifs <;> omega

theorem wiederholung_wechsel (p : Paar) :
    treffer p =
      (punkt (p false false) false + punkt (p true true) true) +
      (punkt (p false true) true + punkt (p true false) false) := by
  unfold treffer zeile
  omega

theorem ueber_zwei (p : Paar) (h : 2 < treffer p) :
    ¬ unabhaengig p ∧ ∃ alt, ∀ z, p alt z = some z := by
  refine ⟨fun he => (zwei p he).not_gt h,?_⟩
  by_contra hn
  have l := mt (grenzen p false).2.mp (fun hh => hn ⟨false,hh⟩)
  have r := mt (grenzen p true).2.mp (fun hh => hn ⟨true,hh⟩)
  have hl := (grenzen p false).1
  have hr := (grenzen p true).1
  unfold treffer at h
  omega

def gesamt (s : Serie) := ∑ i, treffer (s i)

theorem sechzehn (s : Serie) :
    gesamt s + (∑ i, zeilenzahl (s i) 0) = 8 + ∑ i, zeilenzahl (s i) 2 := by
  rw [gesamt,← sum_add_distrib]
  simp only [bilanz,sum_add_distrib]
  simp

theorem acht_texte (s : Serie) :
    gesamt s + (∑ i, texte (s i) 0) = 8 + ∑ i, texte (s i) 2 := by
  rw [gesamt,← sum_add_distrib]
  simp only [textbilanz,sum_add_distrib]
  simp

theorem hoechstens_acht (s : Serie) (h : ∀ i, unabhaengig (s i)) : gesamt s ≤ 8 := by
  calc
    gesamt s ≤ ∑ _ : Fin 4, (2 : ℕ) := sum_le_sum fun i _ => zwei (s i) (h i)
    _ = 8 := by simp

theorem vollstaendig (s : Serie) : gesamt s = 16 ↔ ∀ i, voll (s i) := by
  have bound : ∀ i ∈ (univ : Finset (Fin 4)), treffer (s i) ≤ 4 :=
    fun i _ => (vier (s i)).1
  have eq : gesamt s = 16 ↔
      (∑ i, treffer (s i)) = ∑ _ : Fin 4, (4 : ℕ) := by simp [gesamt]
  rw [eq,sum_eq_sum_iff_of_le bound]
  simp [fun i => (vier (s i)).2]

section Fehler

/-- Getrennte externe Zählung vollständiger Gegenantworten und
nicht zuordenbarer Handlungen. Letztere können auch unvollständige
oder zu lange Eingaben sein. -/
def gegen (p : Paar) (alt : Bool) :=
  punkt (p alt false) true + punkt (p alt true) false

def offen (p : Paar) (alt : Bool) :=
  (if p alt false = none then 1 else 0) + (if p alt true = none then 1 else 0)

theorem fehlerarten (p : Paar) (alt : Bool) :
    zeile p alt + gegen p alt + offen p alt = 2 := by
  have klass (x : Antwort) :
      punkt x false + punkt x true + (if x = none then 1 else 0) = 1 := by
    cases x with
    | none => rfl
    | some z => cases z <;> rfl
  have a := klass (p alt false)
  have b := klass (p alt true)
  unfold zeile gegen offen
  omega

/-- Eine Summe bis zwei ist auch mit zielabhängiger Reaktion
vereinbar. Hier werden beide Ziele systematisch vertauscht. -/
theorem vertauscht :
    let p : Paar := fun _ z => some (!z)
    treffer p = 0 ∧ ¬ unabhaengig p ∧ ∀ alt, gegen p alt = 2 := by
  unfold unabhaengig
  decide +kernel

/-- Sogar identisches äußeres Verhalten lässt offen, ob das
Zielbit intern unterschieden wurde. Beide Schaltungen folgen
der früheren Antwort bei einem gesperrten zweiten Eingang. -/
def ausgabe (lesen : Bool → Bool) (frei : Bool) : Paar :=
  fun alt z => some (if frei then lesen z else alt)

theorem verborgen :
    ausgabe id false = ausgabe (fun _ => false) false ∧
    unabhaengig (ausgabe id false) ∧
    voll (ausgabe id true) ∧ ¬ voll (ausgabe (fun _ => false) true) := by
  refine ⟨rfl,?_⟩
  unfold unabhaengig voll
  decide +kernel

end Fehler

section Ansicht

/-- Bei einer deterministischen Entscheidung kann auch eine
abweichende Vorgeschichte den Unterschied erzeugen. Erst ihr
Ausschluss erzwingt unterschiedliche sensorische Eingaben. -/
theorem ursprung {S X : Type} (f : S → X → Antwort) (s : Bool → Bool → S)
    (x : Bool → Bool → X)
    (h : 2 < treffer (fun alt z => f (s alt z) (x alt z))) :
    ∃ alt, s alt false ≠ s alt true ∨ x alt false ≠ x alt true := by
  by_contra hn
  push Not at hn
  apply (ueber_zwei _ h).1
  intro alt
  dsimp only
  rw [(hn alt).1,(hn alt).2]

variable {X : Type} [DecidableEq X] (bild : Fin 4 → Bool → Bool → X)

/-- Für jedes Ziel werden die acht vollständigen Bildvorlagen
gesammelt. Der Abgleich prüft nur exakte Gleichheit. -/
def vorlagen (z : Bool) : Finset X :=
  (univ : Finset (Fin 4 × Bool)).image fun u => bild u.1 u.2 z

def vergleich (x : X) : Antwort :=
  if x ∈ vorlagen bild true then some true
  else if x ∈ vorlagen bild false then some false else none

def pruefen (f : X → Antwort) : Serie := fun i alt z => f (bild i alt z)

theorem enthalten (i : Fin 4) (alt z : Bool) :
    bild i alt z ∈ vorlagen bild z :=
  mem_image.mpr ⟨(i,alt),mem_univ _,rfl⟩

/-- Wenn keine Bildvorlage für beide Ziele vorkommt, reicht
eine endliche Nachschlagetabelle für alle 16 Fälle. Eine neue
Bildvariante darf dabei vollständig scheitern. -/
theorem nachschlagen (h : Disjoint (vorlagen bild false) (vorlagen bild true)) :
    gesamt (pruefen bild (vergleich bild)) = 16 ∧
    ∀ x, x ∉ vorlagen bild false ∪ vorlagen bild true → vergleich bild x = none := by
  constructor
  · rw [vollstaendig]
    intro i alt z
    have hz := enthalten bild i alt z
    cases z
    · have nein := disjoint_left.mp h hz
      simp [pruefen,vergleich,nein,hz]
    · simp [pruefen,vergleich,hz]
  · intro x hx
    simp only [mem_union,not_or] at hx
    simp [vergleich,hx.1,hx.2]

theorem trennbar :
    (∃ f : X → Antwort, gesamt (pruefen bild f) = 16) ↔
      Disjoint (vorlagen bild false) (vorlagen bild true) := by
  constructor
  · rintro ⟨f,h⟩
    rw [vollstaendig] at h
    apply disjoint_left.mpr
    intro x h0 h1
    obtain ⟨⟨i,a⟩,_,e0⟩ := mem_image.mp h0
    obtain ⟨⟨j,b⟩,_,e1⟩ := mem_image.mp h1
    have v : f (bild i a false) = some false := h i a false
    have w : f (bild j b true) = some true := h j b true
    change bild i a false = x at e0
    change bild j b true = x at e1
    rw [e0] at v
    rw [e1,v] at w
    cases w
  · exact fun h => ⟨vergleich bild,(nachschlagen bild h).1⟩

end Ansicht
end Research.CrossedRequests
