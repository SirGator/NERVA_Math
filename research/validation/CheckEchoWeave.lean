import Std

/-! E12. Ein Unterrichtsfenster enthält die Anzeige und die optionale
Vorführung des Lernpartners. Die Antworten sind beobachtete Tasten oder
Stille. Die Beweise betreffen die Planung und die externe Auswertung.
Ob Aufzeichnungen diese Voraussetzungen erfüllen, prüfen die Messungen.
-/
namespace Research.EchoWeave

inductive Key | a | d deriving DecidableEq
abbrev Reply := Option Key
abbrev Cue := List Char
abbrev Answers := Cue → Reply
abbrev Frame := Cue × Reply

def train : List Cue :=
  [['g',' '], ['g','l'], [' ','l'], ['l','g'], ['l',' '], ['g','g'], [' ','g'], ['l','l']]

def content (c : Cue) := c.filter (· != ' ')
def target (c : Cue) : Key := if (content c).length = 1 then .a else .d

def alone (c : Cue) : Frame := (c,none)
def miss (first : Answers) (c : Cue) := first c != some (target c)
def middle (first : Answers) (c : Cue) : Frame :=
  (c, if miss first c then some (target c) else none)

theorem corrections (first : Answers) (c : Cue) :
    (middle first c).2 = some (target c) ↔
      first c = none ∨ ∃ k, first c = some k ∧ k ≠ target c := by
  rcases h : first c with _|(_|_) <;> cases ht : target c <;> simp [middle,miss,h,ht]

/-- Die Tabelle der ersten Runde ist nach vollständigem Reiz indiziert.
Jede der fünf mittleren Runden darf eine eigene Reihenfolge haben. -/
def lesson (order : List Cue) (rounds : List (List Cue)) (first : Answers) :=
  order.map alone ++ rounds.flatMap (fun r => r.map (middle first)) ++ order.map alone

def regular (order : List Cue) (first : Answers) :=
  lesson order (List.replicate 5 order) first

def valid (rounds : List (List Cue)) :=
  rounds.length = 5 ∧ ∀ r ∈ rounds, r.Perm train

private theorem reorder (first : Answers) (order : List Cue) (base : order.Perm train)
    (rs : List (List Cue)) (all : ∀ r ∈ rs, r.Perm train) :
    (rs.flatMap (fun r => r.map (middle first))).Perm
      ((List.replicate rs.length order).flatMap (fun r => r.map (middle first))) := by
  induction rs with
  | nil => exact .refl _
  | cons r rs ih =>
    rw [List.length_cons,List.replicate_succ,List.flatMap_cons,List.flatMap_cons]
    exact (((all r (by simp)).trans base.symm).map _).append
      (ih fun t ht => all t (by simp [ht]))

/-- J und H beginnen und enden in umgekehrter Reihenfolge. Bei gleichen
Erstwahlen stimmen die Häufigkeiten sämtlicher Kombinationen aus
Aufgabe und gezeigtem Beispiel überein. Das gilt auch für Stille. -/
theorem matched (rs : List (List Cue)) (h : valid rs) (j tutor : Answers)
    (same : ∀ c ∈ train, j c = tutor c) :
    (lesson train.reverse rs tutor).Perm (regular train.reverse j) := by
  have base : train.reverse.Perm train := List.reverse_perm _
  have mid := reorder tutor _ base rs h.2
  rw [h.1] at mid
  have eq : train.reverse.map (middle tutor) = train.reverse.map (middle j) := by
    apply List.map_congr_left
    intro c hc
    simp [middle,miss,same c (by simpa using hc)]
  simp only [regular,lesson,List.replicate_succ,List.replicate_zero,List.flatMap_cons,
             List.flatMap_nil,eq] at mid ⊢
  exact ((mid.append_left _).append_right _)

def examples (fs : List Frame) := fs.countP fun f => f.2.isSome

private theorem budget (order : List Cue) (first : Answers) :
    (regular order first).length = 7 * order.length ∧
      examples (regular order first) = 5 * order.countP (miss first) := by
  have shown : ((fun f : Frame => f.2.isSome) ∘ middle first) = miss first := by
    funext c
    cases h : miss first c <;> simp [middle,h]
  simp only [regular,lesson,examples,List.replicate_succ,List.replicate_zero,List.flatMap_cons,
    List.flatMap_nil,List.length_append,List.length_map,List.countP_append,List.countP_map,shown]
  simp [Function.comp_def,alone]
  omega

theorem limits (rs : List (List Cue)) (h : valid rs) (first : Answers) :
    let fs := lesson train.reverse rs first
    fs.length = 56 ∧ examples fs = 5 * train.countP (miss first) ∧ examples fs ≤ 40 := by
  intro fs
  have perm := matched rs h first first (by intros; rfl)
  have size := perm.length_eq
  have count : examples fs = examples (regular train.reverse first) := perm.countP_eq _
  obtain ⟨hl,he⟩ := budget train.reverse first
  have n : train.length = 8 := rfl
  have le : train.countP (miss first) ≤ train.length := List.countP_le_length
  rw [List.length_reverse] at hl
  rw [List.countP_reverse] at he
  change fs.length = _ at size
  omega

theorem seven (rs : List (List Cue)) (h : valid rs) (first : Answers) (c : Cue) (hc : c ∈ train) :
    ((regular train first).map Prod.fst).count c = 7 ∧
    ((regular train.reverse first).map Prod.fst).count c = 7 ∧
    ((lesson train.reverse rs first).map Prod.fst).count c = 7 := by
  have count (cs : List Cue) (once : cs.count c = 1) :
      ((regular cs first).map Prod.fst).count c = 7 := by
    have a : Prod.fst ∘ alone = id := rfl
    have b : Prod.fst ∘ middle first = id := rfl
    simp [regular,lesson,List.replicate_succ,a,b,once]
  have once : ∀ t ∈ train, train.count t = 1 := by decide +kernel
  have rev := count train.reverse (by rw [List.count_reverse,once c hc])
  have perm := matched rs h first first (by intros; rfl)
  exact ⟨count train (once c hc),rev,((perm.map Prod.fst).count_eq c).trans rev⟩

/-! Der Tutor sieht pro Durchgang den Reiz und die eigene Antwort des
Lernenden. Eine Vorführung ist kein Eintrag in der Antwortstatistik.
Auch die Antworten nach einer Vorführung und die Stille werden gezählt.
-/
abbrev Seen := Cue × Reply

def answersTo (h : List Seen) (c : Cue) :=
  (h.filter fun x => x.1 == c).map Prod.snd

def rare (h : List Seen) : Key :=
  let keys := h.map Prod.snd
  let a := keys.count (some Key.a)
  let d := keys.count (some Key.d)
  if a < d ∨ (a = d ∧ keys.getLast? = some (some Key.d)) then .a else .d

theorem ties (c : Cue) :
    rare [(c,some .a),(c,some .d)] = .a ∧
    rare [(c,some .d),(c,some .a)] = .d ∧
    rare [(c,some .a),(c,some .d),(c,none)] = .d := by
  exact ⟨rfl,rfl,rfl⟩

/-- Zähler und Nenner bleiben natürliche Zahlen. Der Vergleich benutzt
Kreuzprodukte und benötigt keine Rundung. -/
def estimate (xs : List Reply) (k : Key) := (xs.count (some k) + 1, xs.length + 3)

def atLeast (x y : Nat × Nat) := x.1 * y.2 ≥ y.1 * x.2

theorem observe (h : List Seen) (c u : Cue) (r : Reply) :
    answersTo (h ++ [(c,r)]) u = answersTo h u ++ (if c = u then [r] else []) := by
  by_cases eq : c = u <;> simp [answersTo,eq]

/-- Eine weitere Antwort auf dieselbe Aufgabe erhöht genau dann den
Anteil der betrachteten Taste, wenn diese Taste tatsächlich kam.
Auch eine stille Antwort senkt beide Tastenanteile strikt. -/
theorem update (xs : List Reply) (k : Key) (r : Reply) :
    let a := estimate xs k
    let b := estimate (xs ++ [r]) k
    (b.1 * a.2 > a.1 * b.2 ↔ r = some k) ∧ (b.1 * a.2 < a.1 * b.2 ↔ r ≠ some k) := by
  have le : xs.count (some k) ≤ xs.length := List.count_le_length
  by_cases eq : r = some k <;> simp [estimate,eq,Nat.add_mul,Nat.mul_add] <;> omega

private theorem visits (h : List Seen) (c : Cue) :
    (answersTo h c).length = (h.map Prod.fst).count c := by
  rw [answersTo,List.length_map,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  rfl

/-- Noch verfügbare Aufgaben haben in der laufenden Runde keine Antwort.
Jede vollständige frühere Runde liefert genau eine Antwort pro Aufgabe. -/
theorem opportunities (rs : List (List Seen)) (current : List Seen)
    (complete : ∀ r ∈ rs, (r.map Prod.fst).Perm train)
    (c : Cue) (known : c ∈ train) (openSlot : c ∉ current.map Prod.fst) :
    (answersTo (rs.flatten ++ current) c).length = rs.length := by
  rw [visits,List.map_append,List.count_append,List.count_eq_zero.mpr openSlot,Nat.add_zero]
  have once : ∀ t ∈ train, train.count t = 1 := by decide +kernel
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatten_cons,List.map_append,List.count_append,
        (complete r (by simp)).count_eq c,once c known,ih (fun t ht => complete t (by simp [ht]))]
    simp [Nat.add_comm]

/-- In den Runden zwei bis sechs wurden die zur Wahl stehenden Aufgaben
ein- bis fünfmal gesehen. Alle Schätzwerte liegen zwischen 1/8 und 3/4.
Die Grenzen werden bei fünf bisherigen Antworten erreicht. -/
theorem estimate_bounds (xs : List Reply) (k : Key) (limit : xs.length ≤ 5) :
    let f := estimate xs k
    f.2 ≤ 8 * f.1 ∧ 4 * f.1 ≤ 3 * f.2 := by
  have le : xs.count (some k) ≤ xs.length := List.count_le_length
  simp only [estimate]
  omega

theorem extreme_estimates :
    estimate (List.replicate 5 none) .a = (1,8) ∧
    estimate (List.replicate 5 (some .d)) .d = (6,8) := by decide

/-- Bei gleicher Zahl von Besuchen hat die Glättung keinen Einfluss
auf die Rangfolge oder die Gleichstände. Gezählt wird die gewählte
Taste unabhängig davon, ob sie die Aufgabe löst. -/
theorem ranking (xs ys : List Reply) (k : Key) (same : xs.length = ys.length) :
    atLeast (estimate xs k) (estimate ys k) ↔ xs.count (some k) ≥ ys.count (some k) := by
  simp only [atLeast,estimate,same,ge_iff_le]
  exact (Nat.mul_le_mul_right_iff (by omega : 0 < ys.length + 3)).trans (by omega)

/-- Die Restliste steht in der Reihenfolge von J. Bei Gleichstand
gewinnt der frühere Kandidat. -/
def choose (better : Cue → Cue → Prop) [DecidableRel better] : List Cue → Option Cue
  | [] => none
  | c :: cs =>
    match choose better cs with
    | none => some c
    | some u => if better c u then some c else some u

theorem selected (better : Cue → Cue → Prop) [DecidableRel better]
    (cs : List Cue) (c : Cue) (eq : choose better cs = some c) : c ∈ cs := by
  induction cs with
  | nil => contradiction
  | cons x xs ih =>
    rw [choose] at eq
    split at eq
    · simp_all
    · split at eq <;> simp_all

def smoothed (h : List Seen) (c u : Cue) :=
  atLeast (estimate (answersTo h c) (rare h)) (estimate (answersTo h u) (rare h))

def raw (h : List Seen) (c u : Cue) :=
  (answersTo h c).count (some (rare h)) ≥ (answersTo h u).count (some (rare h))

instance (h : List Seen) : DecidableRel (smoothed h) := fun _ _ => inferInstanceAs
  (Decidable (_ ≥ _))
instance (h : List Seen) : DecidableRel (raw h) := fun _ _ => inferInstanceAs
  (Decidable (_ ≥ _))

theorem same_selection (rs : List (List Seen)) (current : List Seen) (cs : List Cue)
    (complete : ∀ r ∈ rs, (r.map Prod.fst).Perm train)
    (remaining : ∀ c ∈ cs, c ∈ train ∧ c ∉ current.map Prod.fst) :
    let h := rs.flatten ++ current
    choose (smoothed h) cs = choose (raw h) cs := by
  intro h
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [choose,choose,ih fun u hu => remaining u (by simp [hu])]
    cases eq : choose (raw h) cs with
    | none => rfl
    | some u =>
      have hc := remaining c (by simp)
      have hu := remaining u (by simp [selected _ _ _ eq])
      have n : (answersTo h c).length = (answersTo h u).length :=
        (opportunities rs current complete c hc.1 hc.2).trans
          (opportunities rs current complete u hu.1 hu.2).symm
      have compare : smoothed h c u ↔ raw h c u := ranking _ _ _ n
      simp only [compare]

/-- Sind die Anteile gleich, wählt H den ersten noch offenen Reiz
von J. Insbesondere erzwingt die Auswahl keine geänderte Reihenfolge. -/
theorem tied_selection (h : List Seen) (c : Cue) (cs : List Cue)
    (tied : ∀ u ∈ cs, estimate (answersTo h c) (rare h) = estimate (answersTo h u) (rare h)) :
    choose (smoothed h) (c :: cs) = some c := by
  rw [choose]
  cases eq : choose (smoothed h) cs with
  | none => rfl
  | some u =>
    have win : smoothed h c u := by
      unfold smoothed
      rw [tied u (selected _ _ _ eq)]
      exact Nat.le_refl _
    simp [win]

/-! Dieselben Buchstabenfolgen in den kompakten und den neuen breiten
Anzeigen. Die eigene Taste d und die leeren Bilder sind getrennte
Kontrollen. Der folgende Aufgabenschlüssel gilt nur für die Übungen
und die beiden Gruppen von je 28 Transferanzeigen.
-/
def letters := "cfns".toList

def compact : List Cue :=
  letters.flatMap (fun c => [[c],[c,' '],[' ',c],[c,c]]) ++
  letters.flatMap (fun c => (letters.filter (· != c)).map fun d => [c,d])

def wide : List Cue :=
  letters.flatMap (fun c => [[c,' ',' '],[' ',c,' '],[' ',' ',c],[c,' ',c]]) ++
  letters.flatMap (fun c => (letters.filter (· != c)).map fun d => [c,' ',d])

def displays : List Cue :=
  [['a'],['d'],['x'],['x',' '],[' ','x'],['x','x'],[' '],[' ',' ']] ++ train ++ compact ++ wide

theorem design :
    displays.length = 72 ∧ displays.Nodup ∧ compact.length = 28 ∧ wide.length = 28 ∧
    (∀ c ∈ wide, c.length = 3) ∧ (wide.countP fun c => target c == .a) = 12 ∧
    wide.map content = compact.map content := by decide +kernel

def hits (r : Answers) (cs : List Cue) := cs.countP fun c => r c == some (target c)

/-- Wer nur von der Reihenfolge der sichtbaren Buchstaben abhängt,
trifft in beiden Gruppen gleich oft. Gleiche Summen beweisen diese
Abhängigkeit nicht. -/
theorem content_only (p : Answers) :
    hits (fun c => p (content c)) wide = hits (fun c => p (content c)) compact := by
  let score (cs : List Cue) := (cs.map content).countP fun s =>
    p s == some (if s.length = 1 then Key.a else Key.d)
  have both (cs : List Cue) : hits (fun c => p (content c)) cs = score cs := by
    simp [hits,score,target,Function.comp_def]
  rw [both,both]
  unfold score
  rw [design.2.2.2.2.2.2]

theorem equal_totals_different_responses :
    let r : Answers := fun c => if c = ['c'] ∨ c = [' ',' ','f'] then some .a else some .d
    hits r compact = 17 ∧ hits r wide = 17 ∧
    r ['c'] ≠ r ['c',' ',' '] ∧ r ['f'] ≠ r [' ',' ','f'] := by decide +kernel

theorem cursor (p : Nat → Reply) :
    hits (fun c => p c.length) wide ≤ 16 ∧
      (hits (fun c => p c.length) wide = 16 ↔ p 3 = some .d) := by
  have eq : hits (fun c => p c.length) wide = hits (fun _ => p 3) wide := by
    apply List.countP_congr
    intro c hc
    simp [design.2.2.2.2.1 c hc]
  rw [eq]
  generalize p 3 = r
  rcases r with _|(_|_) <;> decide +kernel

/-- Ein einziges Bit über die Belegung einer festen Spalte ergibt
wesentlich höhere Schranken als die Position der Schreibmarke. -/
def oneColumn (i : Nat) (empty full : Reply) : Answers :=
  fun c => if c[i]? = some ' ' then empty else full

theorem column_bounds (x y : Reply) :
    hits (oneColumn 0 x y) wide ≤ 24 ∧ hits (oneColumn 1 x y) wide ≤ 20 ∧
    hits (oneColumn 2 x y) wide ≤ 24 := by
  rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> decide +kernel

theorem column_sharp :
    hits (oneColumn 0 (some .a) (some .d)) wide = 24 ∧
    hits (oneColumn 1 (some .d) (some .a)) wide = 20 ∧
    hits (oneColumn 2 (some .a) (some .d)) wide = 24 := by decide +kernel

/-- Diese Regel prüft nur, ob die Anzeige mindestens zwei Spalten
hat und beide Randplätze besetzt sind. Sie besteht beide Prüfungen,
scheitert jedoch bei gleichem Inhalt und gleicher Breite mit einer
Randlücke. -/
def ends : Answers := fun c =>
  if c.length ≥ 2 ∧ c.head? ≠ some ' ' ∧ c.getLast? ≠ some ' ' then some .d else some .a

theorem perfect_without_general_count :
    hits ends wide = 28 ∧ hits ends compact = 28 ∧
    content ['c',' ','f'] = content ['c','f',' '] ∧
    ends ['c',' ','f'] = some .d ∧ ends ['c','f',' '] = some .a ∧
    ['c','f',' '] ∉ displays := by decide +kernel

/-- Vertauschte Zuordnungen liefern in der Übung eine vollständig
ausgeglichene Antwortverteilung und dennoch keinen einzigen Treffer. -/
def opposite : Answers := fun c => if target c = .a then some .d else some .a

theorem balance_without_hits :
    (train.map opposite).count (some .a) = 4 ∧
    (train.map opposite).count (some .d) = 4 ∧
    hits opposite train = 0 ∧ examples (regular train opposite) = 40 := by decide +kernel

end Research.EchoWeave
