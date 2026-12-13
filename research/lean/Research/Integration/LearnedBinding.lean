import Research.Cognitive.ContextContact
import Research.Cognitive.RelativeBinding

/-! # Beide Randrollen in einem gemeinsamen Kontaktspeicher lernen

Die Eingabe enthält gerichtete Nachbarschaften und eine von zwei
Abfragen. Der Lehrer zeigt jeweils nur das gewünschte Zeichen. Der
Speicher vergleicht es mit jedem lokalen Zentrum. Die Zuordnung der
Abfragen zu den beiden Richtungen wird allein durch die Beispiele
festgelegt. Voraussetzung sind eine gemeinsame Zeichenkodierung, die
Randmarken und die gemeinsame Nutzung der Kontakte an allen Orten. -/

namespace Research.Integration.LearnedBinding

open Research.Cognitive.ContextContact
open Research.Cognitive.RelativeBinding

universe u
variable {α : Type u}

/-- Ein Kontakt pro Abfrage, Richtung und Nachbarwert. Verschiedene
Zentren im gleichen Kontext wirken auf denselben Zustand. -/
abbrev Bank (α : Type u) := Bool → Side → Option α → State

def gate (bank : Bank α) (cue : Bool) : Gate α :=
  fun d a => active (bank cue d a)

variable [DecidableEq α]

/-- Ein Beispiel. Nur die zum Kontakt passenden Paare liefern Evidenz.
Die Lage des Zielzeichens und die gewünschte Seite werden nicht übergeben. -/
def train (bank : Bank α) (cue : Bool) (xs : List α) (teacher : α) : Bank α :=
  fun c d n =>
    if c = cue then
      (pairs xs).foldl (fun s p =>
        update s (decide (d = p.side ∧ n = p.neighbor)) (decide (p.center = teacher)))
        (bank c d n)
    else bank c d n

/-- Dasselbe Wort wird für beide Abfragen gezeigt. `first` legt für
den Lehrer fest, welche Abfrage das erste Zeichen verlangt. -/
def lesson (bank : Bank α) (first : Bool) (x y : α) : Bank α :=
  train (train bank first [x, y] x) (!first) [x, y] y

/-- Sechs Beispiele ab leerem Speicher. -/
def course (first : Bool) (x y z : α) : Bank α :=
  let b := lesson (fun _ _ _ => .empty) first x y
  lesson (lesson b first y z) first z x

/-- Externes Kriterium für die erlernte Richtung. -/
def role (first c : Bool) : Side := if c = first then .left else .right

private def inside (d : Side) (x y : α) : α :=
  if d = .left then x else y

private theorem skipped (s : State) (b : Bool) : update s false b = s := rfl

/-- Für ein ungleiches Paar erhält jeder Randkontakt genau einen
Beleg. Der innere Nachbar auf derselben Seite erhält die entgegengesetzte
Evidenz. -/
private theorem lesson_effect (b : Bank α) (first c : Bool) (d : Side) (n : Option α)
    {x y : α} (h : x ≠ y) :
    lesson b first x y c d n =
      match n with
      | none => update (b c d n) true (decide (d = role first c))
      | some a => update (b c d n) (decide (a = inside d x y)) (!decide (d = role first c)) := by
  cases first <;> cases c <;> cases d <;> cases n <;>
    simp [lesson, train, pairs, scan, edge, skipped, role, inside, h, Ne.symm h]

private theorem at_most_one {x y z : α} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (a : α) (coincidence : Bool) :
    active (update (update (update .empty (decide (a = x)) coincidence)
      (decide (a = y)) coincidence) (decide (a = z)) coincidence) = false := by
  by_cases ax : a = x
  · subst a
    cases coincidence <;> simp [xy, Ne.symm zx] <;> rfl
  by_cases ay : a = y
  · subst a
    cases coincidence <;> simp [Ne.symm xy, yz] <;> rfl
  by_cases az : a = z
  · subst a
    cases coincidence <;> simp [zx, Ne.symm yz] <;> rfl
  simp [ax, ay, az, skipped] <;> rfl

/-- Bei jeder Abfrage ist genau der gewünschte Randkontakt aktiv.
Innere Nachbarn kommen je Richtung höchstens einmal vor. Auch völlig
unbekannte Zeichen können daher keine falschen Kontakte öffnen. -/
theorem acquired (first : Bool) {x y z : α} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (c : Bool) (d : Side) (n : Option α) :
    gate (course first x y z) c d n = boundary (role first c) d n := by
  unfold gate course
  simp only [lesson_effect _ _ _ _ _ zx, lesson_effect _ _ _ _ _ yz, lesson_effect _ _ _ _ _ xy]
  cases n with
  | none =>
    by_cases h : d = role first c <;> simp [boundary, h] <;> rfl
  | some a =>
    cases d with
    | left => exact at_most_one xy yz zx a _
    | right => exact at_most_one yz zx xy a _

/-- Derselbe unveränderte Speicher beantwortet beide Abfragen für
jede Länge, beliebige Wiederholungen und Zeichen außerhalb des Kurses.
Beide Zuordnungen der Abfragesignale sind zugelassen. -/
theorem joint_transfer (first : Bool) {x y z : α} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (xs : List α) :
    let b := course first x y z
    read (gate b first) xs = xs.head?.toList ∧
    read (gate b (!first)) xs = xs.getLast?.toList := by
  dsimp only
  rw [read_of_learned (acquired first xy yz zx first),
      read_of_learned (acquired first xy yz zx (!first))]
  cases first <;> exact ⟨rfl, rfl⟩

end Research.Integration.LearnedBinding
