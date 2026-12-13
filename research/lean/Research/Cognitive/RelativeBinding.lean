import Std

/-! # Bindung an einen relativen Rand

Zwei Abfragen verlangen das erste oder letzte Zeichen derselben Folge.
Ein Code, der nur die Häufigkeiten der Zeichen behält, verliert schon vor
dem Auslesen die dafür nötige Information. Gerichtete Nachbarschaften
erhalten sie auch bei beliebig langen Folgen und unbekannten Zeichen.

Das Alphabet, die Segmentgrenzen und die Richtungen sind hier vorgegeben.
Der positive Satz beschreibt die Wirkung einer bestimmten Kontaktbelegung.
Wie diese Belegung aus Erfahrungen entsteht, ist eine eigene Frage. -/

namespace Research.Cognitive.RelativeBinding

universe u v
variable {α : Type u} {β : Type v}

/-- Richtung des Nachbarn relativ zum Zeichen, das weitergegeben werden kann. -/
inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

/-- Externes Kriterium. Bei leerer Folge gibt es keine Antwort. -/
def answer : Side → List α → Option α
  | .left => List.head?
  | .right => List.getLast?

/-- Diese Bedingung lässt die Größe des Codes und seine Berechnung offen. -/
def PermutationInvariant (encode : List α → β) : Prop :=
  ∀ ⦃xs ys⦄, List.Perm xs ys → encode xs = encode ys

theorem swap_ends (x y : α) (middle : List α) :
    List.Perm (x :: (middle ++ [y])) (y :: (middle ++ [x])) :=
  ((List.perm_middle.cons x).trans (List.Perm.swap y x (middle ++ []))).trans
    (List.perm_middle.symm.cons y)

private theorem answer_ends (s : Side) (x y : α) (middle : List α) :
    answer s (x :: (middle ++ [y])) = some (if s = .left then x else y) := by
  cases s with
  | left => rfl
  | right => exact List.getLast?_concat (l := x :: middle)

/-- Bei fester Frage muss mindestens eine von zwei vertauschten Folgen
scheitern. Auch ein beliebig großer deterministischer Leser ist betroffen.
Das gilt für jeden festen Lernstand, sofern er nur den Code und die Frage
sieht. -/
theorem no_shared_answer (encode : List α → β) (inv : PermutationInvariant encode)
    (decode : Side → β → Option α) (s : Side) {x y : α} (hne : x ≠ y)
    (middle : List α) :
    ¬ (decode s (encode (x :: (middle ++ [y]))) = answer s (x :: (middle ++ [y])) ∧
       decode s (encode (y :: (middle ++ [x]))) = answer s (y :: (middle ++ [x]))) := by
  rintro ⟨h₁, h₂⟩
  have eq := h₁.symm.trans ((congrArg (decode s) (inv (swap_ends x y middle))).trans h₂)
  rw [answer_ends, answer_ends] at eq
  cases s <;> simp [hne, Ne.symm hne] at eq

/-- Ein gerichtetes Paar enthält keine absolute Position. Beide Ränder
verwenden dieselbe Marke `none`. -/
structure Pair (α : Type u) where
  side : Side
  neighbor : Option α
  center : α

/-- Jede Kante liefert je einen Kontakt für jedes vorhandene Zentrum. -/
def edge (a b : Option α) : List (Pair α) :=
  (a.map fun x => Pair.mk .right b x).toList ++
  (b.map fun y => Pair.mk .left a y).toList

/-- Der erste Parameter ist der bereits gesehene Nachbar. Nach dem
letzten Element folgt die rechte Randmarke. -/
def scan (prev : Option α) : List (Option α) → List (Pair α)
  | [] => edge prev none
  | x :: xs => edge prev x ++ scan x xs

def pairs (xs : List α) : List (Pair α) := scan none (xs.map some)

/-- Ein Tor ist für alle Orte und alle möglichen Zentren gleich. -/
abbrev Gate (α : Type u) := Side → Option α → Bool

def route (g : Gate α) (p : Pair α) : Option α :=
  if g p.side p.neighbor then some p.center else none

/-- Alle Vorschläge bleiben erhalten, auch wenn sie einander widersprechen. -/
def read (g : Gate α) (xs : List α) : List α :=
  (pairs xs).filterMap (route g)

/-- Genau der Kontakt zur Randmarke auf der gewählten Seite ist offen. -/
def boundary (s : Side) : Gate α := fun d a => a.isNone && decide (d = s)

private theorem from_inside (s : Side) (a : α) (xs : List α) :
    (scan (some a) (xs.map some)).filterMap (route (boundary s)) =
      (if s = .left then [] else (a :: xs).getLast?.toList) := by
  induction xs generalizing a with
  | nil => cases s <;> rfl
  | cons b bs ih =>
    cases s <;> exact ih b

/-- Die gleiche Belegung verarbeitet jede Länge einschließlich der
Einzelfolge. Die Frage darf bei der Wahl des Tors frei kodiert sein.
Das externe Kriterium wird ausschließlich im Satz zum Vergleich benutzt. -/
theorem read_of_learned {g : Gate α} {s : Side}
    (learned : ∀ d a, g d a = boundary s d a) (xs : List α) :
    read g xs = (answer s xs).toList := by
  rw [show g = boundary s from funext fun d => funext (learned d)]
  cases xs with
  | nil => cases s <;> rfl
  | cons a xs =>
    simp only [read, pairs, List.map_cons, scan, List.filterMap_append, from_inside]
    cases s <;> simp [edge, route, boundary, answer]

/-- Sogar nach beliebiger Umsortierung der Paare ist der Vorschlag
eindeutig. Der Leser benötigt daher keine Reihenfolge der Kontakte. -/
theorem unordered_pairs_suffice {g : Gate α} {s : Side}
    (learned : ∀ d a, g d a = boundary s d a)
    {xs : List α} {ps : List (Pair α)} (reordered : ps.Perm (pairs xs)) :
    ps.filterMap (route g) = (answer s xs).toList := by
  have p := reordered.filterMap (route g)
  change List.Perm _ (read g xs) at p
  rw [read_of_learned learned] at p
  cases h : answer s xs <;> rw [h] at p
  case none => exact p.eq_nil
  case some => exact List.perm_singleton.mp p

private theorem no_internal {g : Gate α} {x : α}
    (one : read g [x] = [x]) (two : read g [x, x] = [x]) :
    g .left (some x) = false ∧ g .right (some x) = false := by
  cases a : g .left none <;> cases b : g .right none
  all_goals simp [read, pairs, scan, edge, route, a, b] at one
  all_goals
    cases c : g .left (some x) <;> cases d : g .right (some x) <;>
      simp [read, pairs, scan, edge, route, a, b, c, d] at two ⊢

/-- Kriterium für dieses Ausleseverfahren. Pro Zeichen genügen eine
Einzelfolge und eine Verdopplung. Ein einziges verschiedenes Paar legt
die Richtung fest. Doppelte Vorschläge desselben Zeichens zählen dabei
als zwei Signale. Mit nachträglicher Zusammenfassung wäre die Aussage
neu zu prüfen. -/
theorem gate_of_short_tests {g : Gate α} {s : Side} {x y : α} (distinct : x ≠ y)
    (diag : ∀ z, read g [z] = [z] ∧ read g [z, z] = [z])
    (cross : read g [x, y] = (answer s [x, y]).toList) :
    ∀ d a, g d a = boundary s d a := by
  have off (z : α) := no_internal (diag z).1 (diag z).2
  intro d a
  cases a with
  | some z =>
    cases d with
    | left => exact (off z).1
    | right => exact (off z).2
  | none =>
    cases s <;> cases l : g .left none <;> cases r : g .right none
    all_goals
      simp [read, pairs, scan, edge, route, answer, l, r, (off x).1, (off y).2,
        distinct, Ne.symm distinct] at cross
    all_goals cases d <;> simp [boundary, l, r]

private theorem scan_split (prev : Option α) (xs ys : List (Option α)) :
    scan prev (xs ++ none :: ys) = scan prev xs ++ scan none ys := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, scan, ih, List.append_assoc]

/-- Grenze des Modells. Eine innere Randmarke liefert für zwei Segmente
beide Vorschlagslisten. Die Auswahl des gemeinten Wortes bleibt offen. -/
theorem two_segments (g : Gate α) (xs ys : List α) :
    (scan none (xs.map some ++ none :: ys.map some)).filterMap (route g) =
      read g xs ++ read g ys := by
  rw [scan_split, List.filterMap_append]
  rfl

end Research.Cognitive.RelativeBinding
