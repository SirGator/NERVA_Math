import Std

/-! E13. Das Labor bewertet zwölf Übungen und 24 neue Anzeigen in drei
Spalten. Jede Spalte enthält einen Buchstaben oder ein Leerzeichen.
Die Schranken gelten für eine feste Antwortregel je Prüfung. Eine Regel,
die sich den bisherigen Prüfverlauf merkt, ist damit nicht erfasst.
Auch aus einer Überschreitung folgt kein bestimmter innerer Mechanismus.
-/
namespace Research.EchoGrid

inductive Key | a | d deriving DecidableEq
abbrev Reply := Option Key
structure Grid where
  left : Char
  mid : Char
  right : Char
  deriving DecidableEq

abbrev Task := Grid × Key
abbrev Rule := Grid → Reply

def cells (g : Grid) := [g.left,g.mid,g.right]
def single (x y z : Char) : Task := (⟨x,y,z⟩,.a)
def double (x y z : Char) : Task := (⟨x,y,z⟩,.d)

def train : List Task :=
  [single 'g' ' ' ' ', double 'g' 'l' ' ', single ' ' 'l' ' ', double 'l' ' ' 'g',
   single ' ' ' ' 'g', double ' ' 'g' 'l', single 'l' ' ' ' ', double 'l' 'g' ' ',
   single ' ' 'g' ' ', double 'g' ' ' 'l', single ' ' ' ' 'l', double ' ' 'l' 'g']

def six (x y : Char) :=
  [single x ' ' ' ',single ' ' x ' ',single ' ' ' ' x,
   double x y ' ',double x ' ' y,double ' ' x y]

def fresh := six 'b' 'k' ++ six 'k' 'u' ++ six 'u' 'v' ++ six 'v' 'b'

def shape (t : Task) := (cells t.1).map (· != ' ')

theorem design :
    train.length = 12 ∧ fresh.length = 24 ∧ ((train ++ fresh).map Prod.fst).Nodup ∧
    (∀ t ∈ train ++ fresh, (cells t.1).length = 3 ∧
      (shape t).count true = (if t.2 = .a then 1 else 2) ∧
      (train.map shape).count (shape t) = 2 ∧ (fresh.map shape).count (shape t) = 4) := by
  decide +kernel

def correct (r : Rule) (t : Task) := r t.1 == some t.2
def hits (r : Rule) (ts : List Task) := ts.countP (correct r)

theorem shuffle (r : Rule) {s t : List Task} (h : s.Perm t) : hits r s = hits r t :=
  h.countP_eq _

theorem cursor (p : Nat → Reply) :
    hits (fun g => p (cells g).length) fresh = (if p 3 = none then 0 else 12) := by
  change hits (fun _ => p 3) fresh = _
  generalize p 3 = r
  rcases r with _|(_|_) <;> decide +kernel

/-! Die erste gelesene Spalte ist fest. Anhand ihres genauen Zeichens
darf die Regel die zweite Spalte wählen. Die beiden übrigen Spalten
stehen in Leserichtung. Die Wahl true bezeichnet die linkere der beiden.
-/
inductive Col | left | mid | right deriving DecidableEq

def place (i : Col) (x y z : Char) : Grid :=
  match i with
  | .left => ⟨x,y,z⟩
  | .mid => ⟨y,x,z⟩
  | .right => ⟨y,z,x⟩

def first (i : Col) (g : Grid) :=
  match i with
  | .left => g.left
  | .mid => g.mid
  | .right => g.right

def look (i : Col) (which : Bool) (g : Grid) :=
  (first i g, if which then (if i = .left then g.mid else g.left)
              else (if i = .right then g.mid else g.right))

def scan (i : Col) (choose : Char → Bool) (g : Grid) := look i (choose (first i g)) g

/-- In jeder Dreiergruppe hat der erste Reiz eine andere Sollantwort
als beide übrigen. Je nach zweiter Spalte ist genau einer der beiden
übrigen Reize vom ersten ununterscheidbar. -/
structure Trio where
  pivot : Task
  earlier : Task
  later : Task

def tasks (t : Trio) := [t.pivot,t.earlier,t.later]
def alternative (t : Trio) (which : Bool) := if which then t.earlier else t.later

def groups (i : Col) (prev x next : Char) : List Trio :=
  let filled : Trio :=
    ⟨(place i x ' ' ' ',.a),
     (place i x ' ' (if i = .right then prev else next),.d),
     (place i x (if i = .left then next else prev) ' ',.d)⟩
  let blank : Trio :=
    ⟨(place i ' ' x next,.d),(place i ' ' x ' ',.a),(place i ' ' ' ' next,.a)⟩
  [filled,blank]

def partition (i : Col) :=
  groups i 'v' 'b' 'k' ++ groups i 'b' 'k' 'u' ++
  groups i 'k' 'u' 'v' ++ groups i 'u' 'v' 'b'

theorem split (i : Col) :
    (partition i).length = 8 ∧ ((partition i).flatMap tasks).Perm fresh ∧
    ∀ t ∈ partition i, ∀ b : Bool,
      look i b t.pivot.1 = look i b (alternative t b).1 ∧
      t.pivot.2 ≠ (alternative t b).2 := by
  cases i <;> decide +kernel

def paired (i : Col) (choose : Char → Bool) (t : Trio) :=
  alternative t (choose (first i t.pivot.1))

def both (i : Col) (choose : Char → Bool) (r : Rule) (t : Trio) :=
  correct r t.pivot && correct r (paired i choose t)

private theorem local_bound (i : Col) (choose : Char → Bool) (r : Rule) (t : Trio) :
    hits r (tasks t) ≤ 2 + if both i choose r t then 1 else 0 := by
  cases h : choose (first i t.pivot.1) <;>
    cases hp : correct r t.pivot <;> cases he : correct r t.earlier <;>
    cases hl : correct r t.later <;> simp [hits,tasks,both,paired,alternative,h,hp,he,hl]

/-- Bei k Treffern müssen für jede Wahlstrategie mindestens k − 16
der acht disjunkten Paare beidseitig gelöst sein. Bei festen zwei
Spalten unterscheidet sich jedes Paar nur in der ausgelassenen Spalte. -/
theorem paired_bound (i : Col) (choose : Char → Bool) (r : Rule) :
    hits r fresh ≤ 16 + (partition i).countP (both i choose r) := by
  have sum (ts : List Trio) :
      hits r (ts.flatMap tasks) ≤ 2 * ts.length + ts.countP (both i choose r) := by
    induction ts with
    | nil => exact Nat.le_refl _
    | cons t ts ih =>
      have one := local_bound i choose r t
      simp only [hits,List.flatMap_cons,List.countP_append,List.length_cons,List.countP_cons] at one ih ⊢
      omega
  have bound := sum (partition i)
  rw [(split i).1,shuffle r (split i).2.1] at bound
  exact bound

theorem indistinguishable (i : Col) (choose : Char → Bool) (t : Trio) (ht : t ∈ partition i) :
    scan i choose t.pivot.1 = scan i choose (paired i choose t).1 ∧
    t.pivot.2 ≠ (paired i choose t).2 := by
  obtain ⟨equal,ne⟩ := (split i).2.2 t ht (choose (first i t.pivot.1))
  have same : first i t.pivot.1 = first i (paired i choose t).1 := congrArg Prod.fst equal
  refine ⟨?_,ne⟩
  unfold scan
  rw [← same]
  exact equal

theorem two_columns (i : Col) (choose : Char → Bool) (read : Char × Char → Reply) :
    hits (fun g => read (scan i choose g)) fresh ≤ 16 := by
  let r : Rule := fun g => read (scan i choose g)
  have noPair : (partition i).countP (both i choose r) = 0 := by
    apply List.countP_eq_zero.mpr
    intro t ht
    obtain ⟨equal,ne⟩ := indistinguishable i choose t ht
    simp [both,correct,r,equal]
    grind
  have bound := paired_bound i choose r
  rw [noPair] at bound
  exact bound

theorem one_column (i : Col) (read : Char → Reply) :
    hits (fun g => read (first i g)) fresh ≤ 16 :=
  two_columns i (fun _ => true) (fun seen => read seen.1)

/-- Eine einzelne feste Spalte erreicht schon die Schranke. Dasselbe
gilt für die in E12 erfolgreiche Regel über die beiden Randplätze. -/
def occupied (i : Col) : Rule := fun g => if first i g = ' ' then some .a else some .d
def ends : Rule := fun g => if g.left ≠ ' ' ∧ g.right ≠ ' ' then some .d else some .a

theorem sharp (i : Col) :
    hits (occupied i) fresh = 16 ∧ hits ends fresh = 16 ∧ hits ends train = 8 := by
  cases i <;> decide +kernel

/-! Zusätzlich wertet E13 acht Zeichenfolgen aus. Eine Folge ist
erst dann gelöst, wenn alle drei Platzierungen richtig waren.
-/
def edges := [('b','k'),('k','u'),('u','v'),('v','b')]
def singles (x : Char) := [single x ' ' ' ',single ' ' x ' ',single ' ' ' ' x]
def pairs (x y : Char) := [double x y ' ',double x ' ' y,double ' ' x y]
def sequences (earlier : Bool) :=
  edges.flatMap fun (x,y) => [singles (if earlier then x else y),pairs x y]
def solved (r : Rule) := (sequences true).countP fun ts => ts.all (correct r)

theorem sequence_design :
    (sequences true).flatten = fresh ∧ (sequences true).Perm (sequences false) ∧
    solved (fun _ => some .a) = 4 ∧ solved (fun _ => some .d) = 4 := by decide +kernel

/-- Ist die erste gelesene Spalte leer, kollidiert jedes Buchstabenpaar
mit einem Einzelbuchstaben an der zweiten betrachteten Stelle. Die vier
Kollisionen treffen vier verschiedene Einzelbuchstaben. -/
theorem solved_bound (i : Col) (choose : Char → Bool) (read : Char × Char → Reply) :
    solved (fun g => read (scan i choose g)) ≤ 4 := by
  let r : Rule := fun g => read (scan i choose g)
  let pick (x y : Char) := if choose ' ' then x else y
  have conflict (x y : Char) :
      ¬ ((singles (pick x y)).all (correct r) ∧ (pairs x y).all (correct r)) := by
    let a := if choose ' ' then place i ' ' x ' ' else place i ' ' ' ' y
    let d := place i ' ' x y
    have ha : (a,Key.a) ∈ singles (pick x y) := by
      cases i <;> cases h : choose ' ' <;> simp [singles,pick,h,a,place,single]
    have hd : (d,Key.d) ∈ pairs x y := by
      cases i <;> simp [pairs,d,place,double]
    have eq : scan i choose a = scan i choose d := by
      cases i <;> cases h : choose ' ' <;> simp [scan,look,first,a,d,place,h]
    rintro ⟨yes,no⟩
    have ca := List.all_eq_true.mp yes _ ha
    have cd := List.all_eq_true.mp no _ hd
    simp [correct,r,eq] at ca cd
    grind
  have bound (es : List (Char × Char)) :
      (es.flatMap fun e => [singles (pick e.1 e.2),pairs e.1 e.2]).countP
        (fun ts => ts.all (correct r)) ≤ es.length := by
    induction es with
    | nil => exact Nat.le_refl _
    | cons e es ih =>
      have h := conflict e.1 e.2
      simp only [List.flatMap_cons,List.countP_append,List.length_cons,List.countP_cons,
        List.countP_nil] at *
      grind
  have perm : (sequences true).Perm (sequences (choose ' ')) := by
    cases choose ' '
    · exact sequence_design.2.1
    · exact .refl _
  change solved r ≤ 4
  rw [solved,perm.countP_eq]
  exact bound edges

/-- Nur der erste oder nur der letzte sichtbare Buchstabe lässt jedes
der vier Zeichen in jeder Zielklasse genau dreimal auftreten. -/
def letter (leading : Bool) (g : Grid) :=
  let xs := (cells g).filter (· != ' ')
  if leading then xs.head? else xs.getLast?

def balancedLetters : List (Option Char × Key) :=
  ['b','k','u','v'].flatMap fun c => List.replicate 3 [(some c,Key.a),(some c,Key.d)] |>.flatten

theorem letter_bound (leading : Bool) (read : Option Char → Reply) :
    hits (fun g => read (letter leading g)) fresh ≤ 12 := by
  let project := fun t : Task => (letter leading t.1,t.2)
  let good := fun p : Option Char × Key => read p.1 == some p.2
  have h : (fresh.map project).Perm balancedLetters := by cases leading <;> decide +kernel
  have bound (cs : List Char) :
      (cs.flatMap fun c => (List.replicate 3 [(some c,Key.a),(some c,Key.d)]).flatten).countP
        good ≤ 3 * cs.length := by
    induction cs with
    | nil => exact Nat.le_refl _
    | cons c cs ih =>
      rw [List.flatMap_cons,List.countP_append,List.length_cons]
      have one : (List.replicate 3 [(some c,Key.a),(some c,Key.d)]).flatten.countP good ≤ 3 := by
        rcases h : read (some c) with _|(_|_) <;> simp [good,List.replicate_succ,h]
      omega
  change fresh.countP (good ∘ project) ≤ 12
  rw [← List.countP_map,h.countP_eq]
  exact bound ['b','k','u','v']

/-- Die Belegung aller drei Spalten genügt. Auch der bloße Vergleich
zweier sichtbarer Buchstaben genügt hier, weil keine Verdopplung im
Test vorkommt. Die zweite Regel scheitert bereits an b mit b. -/
def majority : Rule := fun g =>
  if (g.left ≠ ' ' ∧ g.mid ≠ ' ') ∨ (g.mid ≠ ' ' ∧ g.right ≠ ' ') ∨
     (g.left ≠ ' ' ∧ g.right ≠ ' ') then some .d else some .a
def unequal : Rule := fun g => if letter true g ≠ letter false g then some .d else some .a

theorem shortcuts :
    hits majority train = 12 ∧ hits majority fresh = 24 ∧ solved majority = 8 ∧
    hits unequal train = 12 ∧ hits unequal fresh = 24 ∧ solved unequal = 8 ∧
    unequal ⟨'b',' ','b'⟩ = some .a ∧ majority ⟨'b',' ','b'⟩ = some .d := by
  decide +kernel

/-- Die Information, ob ein einziger vorgegebener Buchstabe irgendwo
auftritt, ist eine andere Einschränkung. Er steht auf drei Einzelbildern
und sechs Paarbildern. Damit sind genau 15 Treffer erreichbar. -/
theorem presence (x : Char) (known : x ∈ ['b','k','u','v']) (read : Bool → Reply) :
    hits (fun g => read ((cells g).contains x)) fresh ≤ 15 ∧
    hits (fun g => if (cells g).contains x then some .d else some .a) fresh = 15 := by
  let r (a b : Reply) : Rule := fun g => if (cells g).contains x then a else b
  have eq : (fun g => read ((cells g).contains x)) = r (read true) (read false) := by
    funext g
    unfold r
    cases (cells g).contains x <;> rfl
  rw [eq]
  generalize read true = a
  generalize read false = b
  simp at known
  rcases known with rfl|rfl|rfl|rfl <;>
    rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> decide +kernel

/-! Der Unterrichtspartner verarbeitet nur die jeweils letzte sichtbare
Antwort aus Versuch eins oder drei. Versuch fünf wird nicht mehr
kommentiert. F hat keine Aufgaben und erhält keinerlei Hilfen.
-/
inductive Arm | D | C | I | M | Q | S | N deriving DecidableEq
inductive Visit | second | fourth deriving DecidableEq
inductive Mark | p | q deriving DecidableEq
abbrev Help := Reply × Option Mark

def conditional : Arm → Bool
  | .C | .M | .Q | .S => true
  | _ => false

def review (a : Arm) (v : Visit) (k : Key) (r : Reply) : Help :=
  let hit := r == some k
  let demo := if a = .D ∨ (conditional a ∧ !hit) then some k else none
  let mark := match a with
    | .I | .M => some (if hit then Mark.p else .q)
    | .Q => some (if hit then Mark.q else .p)
    | .S => some (if v = .second then Mark.p else .q)
    | _ => none
  (demo,mark)

def alone : Help := (none,none)

def five (a : Arm) (k : Key) (firstReply thirdReply : Reply) :=
  [alone,review a .second k firstReply,alone,review a .fourth k thirdReply,alone]

abbrev Record := Grid → Reply × Reply
def course (a : Arm) (history : Record) :=
  train.flatMap fun t =>
    (five a t.2 (history t.1).1 (history t.1).2).map fun h => (some t.1,h)
def free : List (Option Grid × Help) := List.replicate 60 (none,alone)

theorem duration (a : Arm) (h : Record) :
    (course a h).length = 60 ∧ free.length = 60 ∧
    (course a h).map Prod.fst = train.flatMap (fun t => List.replicate 5 (some t.1)) := by
  exact ⟨rfl,rfl,rfl⟩

def examples (a : Arm) (h : Record) :=
  (course a h).countP fun e => e.2.1.isSome

/-- S verwendet für jede Aufgabe genau einmal p und einmal q,
unabhängig von der Antwort. Die Vorführungen von S bleiben adaptiv. -/
theorem fixed_counts (h : Record) :
    examples .D h = 24 ∧ examples .I h = 0 ∧ examples .N h = 0 ∧
    ((course .S h).map fun e => e.2.2).count (some .p) = 12 ∧
    ((course .S h).map fun e => e.2.2).count (some .q) = 12 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem dose (a : Arm) (k : Key) (x y : Reply) (h : conditional a) :
    ((five a k x y).countP fun p => p.1.isSome) =
      (if x = some k then 0 else 1) + (if y = some k then 0 else 1) := by
  have ne : a ≠ .D := by rintro rfl; contradiction
  by_cases hx : x = some k <;> by_cases hy : y = some k <;>
    simp [five,review,alone,h,hx,hy,ne]

theorem unaided (a : Arm) (k : Key) (x y : Reply) :
    (five a k x y)[0]? = some alone ∧ (five a k x y)[2]? = some alone ∧
    (five a k x y)[4]? = some alone ∧
    (five a k x y)[1]? = some (review a .second k x) ∧
    (five a k x y)[3]? = some (review a .fourth k y) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Gleiche bisherige Antworten vorausgesetzt, unterscheiden sich die
vier Korrekturzweige nur durch das gezeigte Rückmeldezeichen. -/
theorem demonstration (a : Arm) (v : Visit) (k : Key) (r : Reply) :
    (review a v k r).1 = (if a = .D ∨ (conditional a ∧ r ≠ some k) then some k else none) ∧
    (review .I v k r).2 = (review .M v k r).2 ∧
    review .N v k r = alone ∧ (review .S v k r).2 = some (if v = .second then .p else .q) := by
  by_cases eq : r = some k <;> simp [review,conditional,alone,eq]

/-- Weichen die bisher beobachteten Erfolge ab, können M und Q trotz
vertauschter Zuordnung denselben Buchstaben zeigen. Dann ist auch die
Vorführung verschieden. Ein bloßer Vergleich der Verläufe isoliert
den Zeichenwechsel also nur unter zusätzlichen Voraussetzungen. -/
theorem reversed (v : Visit) (k : Key) (m q : Reply) :
    ((review .M v k m).2 = (review .Q v k q).2 ↔ (m = some k ↔ q ≠ some k)) ∧
    ((review .M v k m).1 = (review .Q v k q).1 ↔ (m = some k ↔ q = some k)) ∧
    review .M v k m ≠ review .Q v k q := by
  by_cases a : m = some k <;> by_cases b : q = some k <;> simp [review,conditional,a,b]

/-- Selbst ein Unterschied von allen Treffern zu keinem Treffer
beim Tausch der Zeichen lässt sich bei konstanter vorheriger Wahl
durch eine feste Zuordnung der sichtbaren Buchstaben erzeugen. -/
def associations : Option Mark → Reply
  | some .p => some .a
  | some .q => some .d
  | none => none

theorem contrast_without_semantics (v : Visit) (k : Key) :
    associations (review .M v k (some .a)).2 = some k ∧
    associations (review .Q v k (some .a)).2 ≠ some k ∧
    associations (review .M v k (some .d)).2 ≠ some k := by
  cases k <;> cases v <;> decide

/-- Eine synthetische Regel übernimmt das Beispiel, falls vorhanden,
und wiederholt sonst die eigene Antwort. In C, M, Q und S ist sie auf
jeder Hilfestelle richtig. Sie wertet kein Rückmeldezeichen aus. -/
theorem copy_or_repeat (a : Arm) (v : Visit) (k : Key) (r : Reply) (h : conditional a) :
    (review a v k r).1.or r = some k := by
  have ne : a ≠ .D := by rintro rfl; contradiction
  by_cases eq : r = some k <;> simp [review,h,eq,ne]

def repaired (k : Key) (x y : Reply) := x ≠ some k ∧ y = some k

/-- Für einen unveränderten ersten und letzten Fehlerzustand kann
die Zwischenkorrektur vollständig verschwinden. Dasselbe richtige
Beispiel an Stelle zwei schließt diesen Verlauf nicht aus. -/
theorem transient (k : Key) (wrong : Reply) (bad : wrong ≠ some k) :
    (review .M .second k wrong).1 = some k ∧ repaired k wrong (some k) ∧
    ¬ repaired k wrong wrong ∧ (review .M .fourth k (some k)).1 = none := by
  simp [review,conditional,bad,repaired]

end Research.EchoGrid
