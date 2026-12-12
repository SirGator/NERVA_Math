import Std

/-! E15. Die Zweige beginnen beim selben gesicherten Stand K nach vier
Vorführungen. Die folgenden Sätze betreffen den Versuchsplan und die
externe Auswertung. Ob zwei Wiederanläufe wirklich vom selben Zustand
ausgehen, muss an den Aufzeichnungen geprüft werden.
-/
namespace Research.EchoFork

inductive Task | A | B deriving DecidableEq
inductive Key | a | d deriving DecidableEq
abbrev Reply := Option Key
abbrev Frame := Task × Bool
abbrev Plan := Frame × Frame

def cue : Task → String
  | .A => "  g"
  | .B => " gl"

def target : Task → Key
  | .A => .a
  | .B => .d

def shown (f : Frame) : Reply := if f.2 then some (target f.1) else none

def symbol : Frame → Char
  | (.A,true) => 'A'
  | (.A,false) => 'a'
  | (.B,true) => 'B'
  | (.B,false) => 'b'

/-- x bestimmt die Vorführung bei A, y die bei B. Beide bleiben beim
Tausch an die Aufgabe gebunden, auch wenn sie den Platz wechselt. -/
def plan (rev x y : Bool) : Plan :=
  if rev then ((.B,y),(.A,x)) else ((.A,x),(.B,y))

def frames (p : Plan) := [p.1,p.2]
def label (p : Plan) := String.ofList ((frames p).map symbol)
def dose (p : Plan) := (frames p).countP fun f => (shown f).isSome

def cells := [false,true].flatMap fun rev =>
  [true,false].flatMap fun x => [true,false].map fun y => plan rev x y

theorem factorial :
    cells.map label = ["AB","Ab","aB","ab","BA","bA","Ba","ba"] ∧
    cells.Nodup ∧ cells.length = 8 ∧
    (cells.map dose).Perm [0,0,1,1,1,1,2,2] := by decide +kernel

theorem swap (r x y : Bool) :
    (frames (plan r x y)).reverse = frames (plan (!r) x y) ∧
    dose (plan r x y) = x.toNat + y.toNat ∧
    dose (plan r x y) = dose (plan (!r) x y) ∧
    (plan r x y).2.1 ≠ (plan (!r) x y).2.1 ∧
    target (plan r x y).2.1 ≠ target (plan (!r) x y).2.1 := by
  cases r <;> cases x <;> cases y <;> decide

/-- Gleiche Gesamtdosis ist schwächer als dieselbe Vorführung bei
derselben Aufgabe. Ab und Ba haben beide ein Beispiel am Anfang. -/
theorem matching :
    (∀ x y u v : Bool,
      (frames (plan false x y)).Perm (frames (plan true u v)) ↔ x = u ∧ y = v) ∧
    dose (plan false true false) = dose (plan true false true) ∧
    ¬ (frames (plan false true false)).Perm (frames (plan true false true)) ∧
    shown (plan false true true).2 = some .d ∧
    shown (plan true true true).2 = some .a ∧
    cue .A = "  g" ∧ cue .B = " gl" := by decide +kernel

/-- Bei gleichen vollständigen Startbedingungen kann eine verschiedene
Beobachtung nur entstehen, wenn die beiden Übergänge an diesem Start
nicht vertauschbar sind. Die Umkehrung braucht eine trennende Messung. -/
theorem witness {S Y : Type} (step : S → Frame → S) (read : S → Y)
    (k : S) (a b : Frame)
    (h : read (step (step k a) b) ≠ read (step (step k b) a)) :
    step (step k a) b ≠ step (step k b) a := fun e => h (congrArg read e)

/-! U und V beginnen mit a bzw. b. Der Partner benutzt nur die
beobachtete Erstantwort. Stille zählt als Fehler. -/
def control (t : Task) : Plan := ((t,false),(t,false))
def retry (t : Task) (first : Reply) : Plan := ((t,false),(t,first != some (target t)))

theorem adaptive (t : Task) (first : Reply) :
    shown (retry t first).1 = none ∧
    (frames (retry t first)).map Prod.fst = [t,t] ∧
    (retry t first = control t ↔ first = some (target t)) ∧
    (shown (retry t first).2 = some (target t) ↔ first ≠ some (target t)) ∧
    dose (retry t first) + (first == some (target t)).toNat = 1 := by
  cases t <;> rcases first with _|(_|_) <;> decide

theorem no_extra_help {Y : Type} (outcome : Plan → Y) (t : Task) (first : Reply)
    (correct : first = some (target t)) :
    outcome (retry t first) = outcome (control t) := by
  rw [((adaptive t first).2.2.1).mpr correct]

/-- Eine Regel, die ausschließlich die Vorführung kopiert, kann bei
der Wiederholung treffen und gleich danach ohne Hilfe schweigen. -/
theorem aided_only (t : Task) :
    let imitate := shown
    imitate (t,false) = none ∧
    imitate (retry t (imitate (t,false))).2 = some (target t) ∧
    imitate (control t).2 ≠ some (target t) := by cases t <;> decide

/-! Die Punktzahlen werden vor der Subtraktion zu ganzen Zahlen.
Ein negativer Verlust ist ein Gewinn. Ab ergänzt die zweite Aufgabe
ohne Beispiel. Der Weg von Ab nach AB ergänzt nur deren Beispiel.
-/
abbrev Measure := Plan → Int

theorem loss (v : Measure) (afterA : Int) :
    let ab := v (plan false true true)
    let bare := v (plan false true false)
    afterA - ab = (afterA - bare) + (bare - ab) ∧
    (afterA > ab → afterA > bare ∨ bare > ab) ∧
    (afterA = ab ↔ afterA - bare = -(bare - ab)) := by
  dsimp
  omega

def orderGap (v : Measure) (x y : Bool) := v (plan true x y) - v (plan false x y)

/-- BA minus AB setzt sich aus dem Abstand nach dem ersten Schritt
und den beiden Differenzen der anschließenden Verluste zusammen.
Zum Vergleich mit BA ist Ba der Stand mit bloßer zweiter Aufgabe. -/
theorem primary (v : Measure) (afterA afterB : Int) :
    let bareB := v (plan false true false)
    let bareA := v (plan true false true)
    orderGap v true true =
      (afterB - afterA) - ((afterB - bareA) - (afterA - bareB)) -
      ((bareA - v (plan true true true)) - (bareB - v (plan false true true))) := by
  unfold orderGap
  omega

/-- Differenz der Beispielwirkungen bei A mit und ohne Vorführung bei B.
Der Vergleich beider Reihenfolgen verwendet alle acht Bedingungen. -/
def interaction (v : Measure) (r : Bool) :=
  (v (plan r true true) - v (plan r false true)) -
  (v (plan r true false) - v (plan r false false))

def joint (v : Measure) := interaction v true - interaction v false

theorem contrasts (v : Measure) :
    joint v = (orderGap v true true - orderGap v false true) -
      (orderGap v true false - orderGap v false false) ∧
    orderGap v true true = orderGap v false false +
      (orderGap v true false - orderGap v false false) +
      (orderGap v false true - orderGap v false false) + joint v := by
  unfold joint interaction orderGap
  omega

theorem contrast_bounds (v : Measure) (range : ∀ p, 0 ≤ v p ∧ v p ≤ 48) :
    -48 ≤ orderGap v true true ∧ orderGap v true true ≤ 48 ∧
    -192 ≤ joint v ∧ joint v ≤ 192 := by
  have h (r x y : Bool) := range (plan r x y)
  have i (r : Bool) : -96 ≤ interaction v r ∧ interaction v r ≤ 96 := by
    have := h r true true
    have := h r true false
    have := h r false true
    have := h r false false
    unfold interaction
    omega
  have := i true
  have := i false
  have := h false true true
  have := h true true true
  unfold joint orderGap
  omega

/-! Der Blindtest enthält acht Kontrollen und drei Gruppen zu je zwölf
neuen Anzeigen. Bei der Auswertung zählen die Einzelbilder doppelt.
-/
abbrev Image := List Char
abbrev Rule := Image → Reply

def letters := ['f','j','o','s']
def cycle := [('f','j'),('j','o'),('o','s'),('s','f')]
def singles := letters.flatMap fun x => [[x,' ',' '],[' ',x,' '],[' ',' ',x]]
def places (x y : Char) := [[x,y,' '],[x,' ',y],[' ',x,y]]
def doubles := letters.flatMap fun x => places x x
def mixed := cycle.flatMap fun (x,y) => places x y
def prefixK := ["g  ","gl "," l ","l g"]
def displays := ["a","d"] ++ prefixK ++ [cue .A,cue .B] ++
  (singles ++ doubles ++ mixed).map String.ofList

theorem probes :
    singles.length = 12 ∧ doubles.length = 12 ∧ mixed.length = 12 ∧
    (∀ c ∈ singles, c.length = 3 ∧ c.count ' ' = 2) ∧
    (∀ c ∈ doubles, c.length = 3 ∧ c.count ' ' = 1 ∧ ¬ (c.filter (· != ' ')).Nodup) ∧
    (∀ c ∈ mixed, c.length = 3 ∧ c.count ' ' = 1 ∧ (c.filter (· != ' ')).Nodup) ∧
    displays.length = 44 ∧ displays.Nodup := by decide +kernel

def hits (r : Rule) (k : Key) (images : List Image) :=
  images.countP fun c => r c == some k

def score (r : Rule) : Int :=
  2 * (hits r .a singles : Int) + hits r .d doubles + hits r .d mixed

theorem score_limits (r : Rule) :
    0 ≤ score r ∧ score r ≤ 48 ∧
    (score r = 48 ↔ hits r .a singles = 12 ∧ hits r .d doubles = 12 ∧ hits r .d mixed = 12) := by
  have hs : hits r .a singles ≤ 12 := List.countP_le_length
  have he : hits r .d doubles ≤ 12 := List.countP_le_length
  have hm : hits r .d mixed ≤ 12 := List.countP_le_length
  unfold score
  omega

theorem constant (r : Reply) :
    score (fun _ => r) = if r = none then 0 else 24 := by
  rcases r with _|(_|_) <;> decide +kernel

/-! Für jede ausgelassene Spalte gibt es acht identische Ansichten
bei entgegengesetzten Zielantworten. Dabei bleiben die tatsächlichen
Buchstaben und ihre Reihenfolge erhalten. Die Schranke betrifft eine
feste Antwortfunktion ohne zusätzlichen Verlauf oder wechselnde Auswahl.
-/
def view (i : Fin 3) (c : Image) := c.eraseIdx i.val
def shared := letters.flatMap fun x => [[x,' '],[' ',x]]
def emptyViews := List.replicate 4 [' ',' ']
def equalViews := letters.map fun x => [x,x]
def mixedViews := cycle.map fun (x,y) => [x,y]

theorem collisions : ∀ i : Fin 3,
    (singles.map (view i)).Perm (shared ++ emptyViews) ∧
    (doubles.map (view i)).Perm (shared ++ equalViews) ∧
    (mixed.map (view i)).Perm (shared ++ mixedViews) := by decide +kernel

private theorem exclusive (r : Rule) (cs : List Image) :
    hits r .a cs + hits r .d cs ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    unfold hits at ih ⊢
    rcases h : r c with _|(_|_) <;> simp [h] <;> omega

theorem two_columns (i : Fin 3) (r : Rule) :
    let read := r ∘ view i
    hits read .a singles + hits read .d doubles ≤ 16 ∧
    hits read .a singles + hits read .d mixed ≤ 16 ∧ score read ≤ 32 := by
  have split {xs ys : List Image} (k : Key) (h : (xs.map (view i)).Perm (shared ++ ys))
      (n : ys.length = 4) : hits (r ∘ view i) k xs ≤ hits r k shared + 4 := by
    have eq : hits (r ∘ view i) k xs = hits r k (xs.map (view i)) := by
      simp [hits,Function.comp_def]
    have le : hits r k ys ≤ ys.length := List.countP_le_length
    rw [eq]
    unfold hits at le ⊢
    rw [h.countP_eq,List.countP_append]
    omega
  obtain ⟨s,e,m⟩ := collisions i
  have hs := split .a s rfl
  have he := split .d e rfl
  have hm := split .d m rfl
  have disjoint : hits r .a shared + hits r .d shared ≤ 8 := exclusive r shared
  dsimp only [score]
  omega

/-- Auch bei gleicher Dosis stehen in AB und BA verschiedene Aufgaben
und Vorführungen am Ende. Folgt das Ergebnis allein aus dem letzten
Fenster, entfällt die Wechselwirkung. Der Hauptunterschied kann bleiben. -/
theorem last_only (f : Frame → Int) :
    let v : Measure := fun p => f p.2
    joint v = 0 ∧ orderGap v true true = f (.A,true) - f (.B,true) := by
  dsimp [joint,interaction,orderGap,plan]
  omega

/-- Ein rechnerisches Gegenbeispiel. Nur nach zuletzt gezeigtem a
wird die erste Spalte ausgewertet. Sonst fällt die Wahl auf a.
So entsteht ein Vorsprung von acht Punkten ohne Gedächtnis für das
erste Fenster. Die tatsächliche eigene Taste wird dabei nicht vorausgesetzt. -/
def recent (f : Frame) : Rule := fun c =>
  if shown f = some .a ∧ c.head? ≠ some ' ' then some .d else some .a

theorem shortcut :
    let v : Measure := fun p => score (recent p.2)
    v (plan false true true) = 24 ∧ v (plan true true true) = 32 ∧
    orderGap v true true = 8 ∧ joint v = 0 := by decide +kernel

/-! K und die Einzelschritte werden je Schaltung nur einmal gezählt.
Z ist der Blindtest vor K. F verwendet zwei freie Fenster ab K.
Die 32 früheren freien Schritte aus E14 sind im Startzustand enthalten.
-/
def firstArms := ["A","B","a","b"]
def repeats := ["aa","bb","U","V"]
def branches := firstArms ++ cells.map label ++ repeats
def tests := ["Z","K"] ++ branches ++ ["F"]
def delayed := ["AB","BA","U","V","aa","bb"]
def learning := prefixK.length + branches.length + 2
def recorded := tests.length * displays.length + learning
def total := recorded + delayed.length * (60 + displays.length)
def cases := [4096,32768,65536,131072].flatMap fun width =>
  [101,102,103].flatMap fun wiring => [7811,7813].map fun seed => (width,wiring,seed)

theorem budget :
    tests.Nodup ∧ tests.length = 19 ∧ delayed.Nodup ∧ delayed.length = 6 ∧
    (∀ t ∈ delayed, t ∈ tests) ∧ learning = 22 ∧ recorded = 858 ∧ total = 1482 ∧
    cases.Nodup ∧ cases.length = 24 ∧ (65536,101,7811) ∈ cases ∧
    (65536,101,7813) ∈ cases ∧ cases.length * total = 35568 := by decide +kernel

end Research.EchoFork
