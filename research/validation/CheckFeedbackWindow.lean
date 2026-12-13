import Mathlib

/-!
H197. Die Versuchssteuerung kennt die Rollen der Fenster. An das
Netz gelangen pro Fenster nur Bild und Kopie der zuletzt tatsächlich
ausgeführten eigenen Taste. Die Ausführungsbestätigung und die
Aufnahme des richtigen Bildes sind Voraussetzungen an den Versuch.
Die Rechnung vergleicht den letzten Lernschritt bei gleichem Vorzustand.
Sie macht keine Aussage über spätere Erkennung oder Motorwahl.
-/
namespace Research.FeedbackWindow

inductive Arm
  | reset
  | view

variable {K B : Type}

inductive Fenster (K B : Type)
  | gesperrt (bild : B) (labor vorschlag : Option K)
  | frei (bild : B) (vorschlag : Option K) (ausgefuehrt : Bool)

open Fenster

def sicht : Fenster K B → B
  | gesperrt b _ _ | frei b _ _ => b

def eigen : Fenster K B → Option K
  | gesperrt _ _ _ => none
  | frei _ v ok => if ok then v else none

theorem quelle (f : Fenster K B) (k : K) :
    eigen f = some k ↔ ∃ b, f = frei b (some k) true := by
  cases f with
  | gesperrt => simp [eigen]
  | frei b v ok => cases ok <;> simp [eigen]

/-- Die Eingabe wird vor der neuen Ausgabe gebildet. Die zweite
Komponente des Resultats ist die noch ausstehende Kopie. -/
def lesen : Option K → List (Fenster K B) → List (B × Option K) × Option K
  | p, [] => ([], p)
  | p, f :: fs =>
    let r := lesen (eigen f) fs
    ((sicht f, p) :: r.1, r.2)

/-- Positionsgenaue Verschiebung um ein Fenster. Auch Pausen und
wiederholte gleiche Tasten bleiben in der Folge unterscheidbar. -/
theorem verschiebung (p : Option K) (fs : List (Fenster K B)) :
    (lesen p fs).1.map Prod.snd ++ [(lesen p fs).2] = p :: fs.map eigen := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih => simp only [lesen, List.map_cons, List.cons_append, ih]

theorem anschluss (p : Option K) (xs ys : List (Fenster K B)) :
    lesen p (xs ++ ys) =
      ((lesen p xs).1 ++ (lesen (lesen p xs).2 ys).1, (lesen (lesen p xs).2 ys).2) := by
  induction xs generalizing p with
  | nil => rfl
  | cons f xs ih => simp only [List.cons_append, lesen, ih]

structure Lektion (K B : Type) where
  demo : Fin 6 → B
  labor : Fin 6 → Option K
  blockiert : Fin 6 → Option K
  bild : Fin 10 → B
  vorschlag : Fin 10 → Option K
  ausgefuehrt : Fin 10 → Bool
  leer : B
  folgebild : Option K → B
  schlussvorschlag : Option K

variable (a : Arm) (l : Lektion K B)

def beobachtung (i : Fin 6) := gesperrt (l.demo i) (l.labor i) (l.blockiert i)
def entscheidung (i : Fin 10) := frei (l.bild i) (l.vorschlag i) (l.ausgefuehrt i)
def letzte := eigen (entscheidung l 9)

def schlussbild := match a with
  | .reset => l.leer
  | .view => l.folgebild (letzte l)

def vorlauf := List.ofFn (beobachtung l) ++ List.ofFn (entscheidung l)
def plan := vorlauf l ++ [gesperrt (schlussbild a l) none l.schlussvorschlag]

theorem laenge : (vorlauf l).length = 16 ∧ (plan a l).length = 17 := by
  simp only [plan, vorlauf, List.length_append, List.length_ofFn, List.length_cons,
    List.length_nil]
  decide

theorem offen (p : Option K) : (lesen p (vorlauf l)).2 = letzte l := by
  rw [vorlauf, List.ofFn_succ_last (f := entscheidung l), ← List.append_assoc, anschluss]
  rfl

/-- Die erste freie Wahl fällt in Fenster 6, die letzte in 15.
Fenster 16 nimmt deren Kopie auf und erzeugt selbst keine weitere. -/
theorem abschluss (p : Option K) :
    lesen p (plan a l) =
      ((lesen p (vorlauf l)).1 ++ [(schlussbild a l, letzte l)], none) := by
  rw [plan, anschluss, offen]
  rfl

theorem bildpaar :
    (lesen none (plan .reset l)).1.getLast? = some (l.leer, letzte l) ∧
    (lesen none (plan .view l)).1.getLast? = some (l.folgebild (letzte l), letzte l) := by
  simp [abschluss, schlussbild]

/-- Aufeinanderfolgende Lektionen haben keine ausstehende Kopie
an der Grenze. Die Gleichheit betrifft die vollständigen Eingaben. -/
theorem trennung (ls : List (Lektion K B)) :
    lesen none (ls.flatMap (plan a)) =
      (ls.flatMap (fun x => (lesen none (plan a x)).1), none) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, anschluss, abschluss, ih, List.flatMap_cons, abschluss]

/-- Streicht man die leeren Einträge, bleibt genau die geordnete
Liste der tatsächlich ausgeführten eigenen Tasten aller Lektionen. -/
theorem vollstaendig (ls : List (Lektion K B)) :
    (lesen none (ls.flatMap (plan a))).1.filterMap Prod.snd =
      ls.flatMap fun x => (List.ofFn (entscheidung x)).filterMap eigen := by
  have h := congrArg (List.filterMap id) (verschiebung (K := K) none (ls.flatMap (plan a)))
  have ende : (lesen none (ls.flatMap (plan a))).2 = none := by rw [trennung]
  rw [ende] at h
  have hilf (x : Lektion K B) :
      (plan a x).filterMap eigen = (List.ofFn (entscheidung x)).filterMap eigen := by
    rw [plan, vorlauf, List.filterMap_append, List.filterMap_append]
    have h₀ : (List.ofFn (beobachtung x)).filterMap eigen = [] := by rfl
    rw [h₀, List.nil_append, show [gesperrt (schlussbild a x) none x.schlussvorschlag].filterMap
      eigen = [] from rfl, List.append_nil]
  simpa only [List.filterMap_append, List.filterMap_map, Function.id_comp,
    List.filterMap_cons_none (show id (none : Option K) = none from rfl),
    List.filterMap_nil, List.append_nil, List.filterMap_flatMap, hilf] using h

section Lernen

open Finset
open scoped symmDiff
variable {I : Type} [DecidableEq I]

/-- Eine Bahn erhält genau bei Kopie ihrer eigenen Taste ein Update.
Die Subtraktion in ℕ sättigt bei null. -/
def lernen (kopie : Bool) (X : Finset I) (w : I → ℕ) (i : I) :=
  if kopie then (if i ∈ X then min 4 (w i + 1) else w i - 1) else w i

theorem ohne_kopie (X : Finset I) (w : I → ℕ) : lernen false X w = w := rfl

theorem begrenzt (k : Bool) (X : Finset I) (w : I → ℕ) (i : I) (h : w i ≤ 4) :
    lernen k X w i ≤ 4 ∧ w i ≤ lernen k X w i + 1 ∧ lernen k X w i ≤ w i + 1 := by
  unfold lernen
  split_ifs <;> omega

/-- Für eine im Folgebild X vorhandene und im Rücksetzbild Y
fehlende Aktivität beträgt der Gewichtsunterschied zwei Schritte.
An einer Sättigungsgrenze bleibt genau ein Schritt. -/
theorem gewicht (X Y : Finset I) (w : I → ℕ) (i : I) (h : w i ≤ 4)
    (hi : i ∈ X \ Y) :
    lernen true X w i = lernen true Y w i + (if w i = 0 ∨ w i = 4 then 1 else 2) := by
  obtain ⟨hx, hy⟩ := mem_sdiff.mp hi
  simp only [lernen, ite_true, hx, hy, ite_false]
  split <;> omega

variable [Fintype I]

def leitend (w : I → ℕ) := univ.filter fun i => 0 < w i

theorem leitung (X : Finset I) (w : I → ℕ) (i : I) :
    i ∈ leitend (lernen true X w) ↔ i ∈ X ∨ 2 ≤ w i := by
  simp only [leitend, mem_filter, mem_univ, true_and, lernen, ite_true]
  by_cases h : i ∈ X <;> simp [h]
  omega

theorem nur_hier (X Y : Finset I) (w : I → ℕ) :
    leitend (lernen true X w) \ leitend (lernen true Y w) =
      (X \ Y).filter fun i => w i ≤ 1 := by
  ext i
  simp only [mem_sdiff, leitung, mem_filter]
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx, hy]
  omega

/-- Der Saldo zählt Hinzugewinne und Verluste getrennt. Gleiche
Anzahlen schließen einen Austausch der leitenden Kontakte nicht aus. -/
theorem saldo (X Y : Finset I) (w : I → ℕ) :
    ((leitend (lernen true X w)).card : ℤ) - (leitend (lernen true Y w)).card =
      (((X \ Y).filter fun i => w i ≤ 1).card : ℤ) -
        ((Y \ X).filter fun i => w i ≤ 1).card := by
  rw [← nur_hier, ← nur_hier]
  have ha := card_inter_add_card_sdiff (leitend (lernen true X w)) (leitend (lernen true Y w))
  have hb := card_inter_add_card_sdiff (leitend (lernen true Y w)) (leitend (lernen true X w))
  rw [inter_comm] at hb
  omega

theorem austausch (X Y : Finset I) (w : I → ℕ) :
    leitend (lernen true X w) ∆ leitend (lernen true Y w) =
      (X ∆ Y).filter fun i => w i ≤ 1 := by
  rw [Finset.symmDiff_def, nur_hier, nur_hier, Finset.symmDiff_def, filter_union]

theorem scharf (X Y : Finset I) (w : I → ℕ) :
    (leitend (lernen true X w) ∆ leitend (lernen true Y w)).card ≤ (X ∆ Y).card ∧
    leitend (lernen true X (fun _ => 0)) ∆ leitend (lernen true Y (fun _ => 0)) = X ∆ Y := by
  rw [austausch, austausch]
  exact ⟨card_filter_le _ _, by simp⟩

variable [DecidableEq K] (muster : B → Finset I) (taste : K) (w : I → ℕ)

/-- Auch im letzten Fenster liest die Bahn nur Bild und Kopie.
Der Arm bestimmt ausschließlich, welches Bild vorliegt. -/
def am_ende :=
  match (lesen none (plan a l)).1.getLast? with
  | none => w
  | some (b, p) => lernen (decide (p = some taste)) (muster b) w

omit [Fintype I] in
theorem andere_bahn (h : letzte l ≠ some taste) : am_ende a l muster taste w = w := by
  simp [am_ende, abschluss, h, ohne_kopie]

theorem letzte_bahn (h : letzte l = some taste) :
    leitend (am_ende .view l muster taste w) ∆ leitend (am_ende .reset l muster taste w) =
      (muster (l.folgebild (some taste)) ∆ muster l.leer).filter fun i => w i ≤ 1 := by
  simp only [am_ende, (bildpaar l).1, (bildpaar l).2, h, decide_true]
  exact austausch _ _ _

end Lernen
end Research.FeedbackWindow
