import Std

/-! E14. Die Auswertung zählt jeweils zwölf Einzelanzeigen, zwölf
Verdopplungen und zwölf ungleiche Paare. Das Gewicht der Einzelanzeigen
gleicht die beiden Zielklassen aus. Die folgenden Grenzen gelten für die
Auswertung. Sie setzen keinen bestimmten inneren Lernvorgang voraus.
-/
namespace Research.EchoSpan

def points (s e m : Nat) := 2*s + e + m
def gap (e m : Nat) := (e-m) + (m-e)

/-- n ist die Anzahl der Anzeigen je Teilgruppe. Bei einer konstanten
Taste beträgt die Punktzahl 2n, bei konstanter Stille null. -/
theorem balanced (n s e m : Nat) (hs : s ≤ n) (he : e ≤ n) (hm : m ≤ n) :
    points s e m = (s+e) + (s+m) ∧
    points s e m + 2*(n-s) + (n-e) + (n-m) = 4*n ∧
    points s e m ≤ 4*n ∧
    (points s e m = 4*n ↔ s = n ∧ e = n ∧ m = n) ∧
    (2*n < points s e m ↔ (n-e)+(n-m) < 2*s) := by
  unfold points
  omega

/-- Der Abstand zwischen den Paararten ist zugleich der Abstand der
beiden Teilvergleiche. Erst ein größerer Vorsprung gegenüber der
konstanten Wahl ergibt einen strikten Vorteil in beiden. -/
theorem separate (n s e m : Nat) :
    points s e m = 2 * min (s+e) (s+m) + gap e m ∧
    (2*n + gap e m < points s e m ↔ n < s+e ∧ n < s+m) := by
  unfold points gap
  omega

theorem limits (s e m : Nat) (hs : s ≤ 12) (he : e ≤ 12) (hm : m ≤ 12) :
    (24 < points s e m → 0 < s ∧ 0 < e+m) ∧
    (36 < points s e m → 12 < s+e ∧ 12 < s+m) ∧
    gap e m ≤ 12 ∧ points s e m + gap e m ≤ 48 := by
  unfold points gap
  omega

/-- Bei gleicher Summe der beiden Paararten können die Treffer
vollständig zwischen ihnen verlagert sein. Auch die ungewichtete Zahl
der Treffer kann zwei Verläufe in umgekehrter Reihenfolge einstufen. -/
theorem raw_ranking :
    points 12 12 0 = points 12 0 12 ∧
    12+1+1 < 0+12+12 ∧ points 12 1 1 > points 0 12 12 := by decide

inductive Key | a | d deriving DecidableEq
abbrev Reply := Option Key
abbrev Cue := List Char
abbrev Rule := Cue → Reply

def letters := ['e','i','m','w']
def cycle := [('e','i'),('i','m'),('m','w'),('w','e')]

def one (x : Char) : List Cue := [[x,' ',' '],[' ',x,' '],[' ',' ',x]]
def two (x y : Char) : List Cue := [[x,y,' '],[x,' ',y],[' ',x,y]]

def singles := letters.flatMap one
def doubles := letters.flatMap fun x => two x x
def mixed := cycle.flatMap fun (x,y) => two x y

theorem design :
    singles.length = 12 ∧ doubles.length = 12 ∧ mixed.length = 12 ∧
    (singles ++ doubles ++ mixed).Nodup ∧
    (∀ c ∈ singles, c.length = 3 ∧ c.count ' ' = 2) ∧
    (∀ c ∈ doubles ++ mixed, c.length = 3 ∧ c.count ' ' = 1) := by decide +kernel

def hits (r : Rule) (k : Key) (cs : List Cue) := cs.countP fun c => r c == some k
def tally (r : Rule) := (hits r .a singles,hits r .d doubles,hits r .d mixed)
def score (r : Rule) := points (hits r .a singles) (hits r .d doubles) (hits r .d mixed)

theorem score_bounds (r : Rule) :
    score r ≤ 48 ∧ (score r = 48 ↔ tally r = (12,12,12)) ∧
    (36 < score r → 12 < hits r .a singles + hits r .d doubles ∧
      12 < hits r .a singles + hits r .d mixed) := by
  have oneBound : hits r .a singles ≤ 12 := List.countP_le_length
  have eqBound : hits r .d doubles ≤ 12 := List.countP_le_length
  have mixBound : hits r .d mixed ≤ 12 := List.countP_le_length
  obtain ⟨_,_,le,full,_⟩ := balanced 12 _ _ _ oneBound eqBound mixBound
  exact ⟨le,by simpa [tally,score] using full,(limits _ _ _ oneBound eqBound mixBound).2.1⟩

theorem constant (r : Reply) :
    score (fun _ => r) = if r = none then 0 else 24 := by
  rcases r with _|(_|_) <;> decide +kernel

/-- Schon die Belegung der ersten Spalte allein schlägt in beiden
Teilvergleichen die konstante Wahl. Eine Regel für Wiederholungen und
eine für ungleiche Formen erreichen die scharfe Grenze 36 jeweils mit
einer völlig verfehlten Paarart. -/
def left : Rule := fun c => if c.head? = some ' ' then some .a else some .d
def repeated : Rule := fun c =>
  let xs := c.filter (· != ' ')
  if xs.Nodup then some .a else some .d
def different : Rule := fun c =>
  let xs := c.filter (· != ' ')
  if xs.head? = xs.getLast? then some .a else some .d

theorem shortcuts :
    tally left = (8,8,8) ∧ score left = 32 ∧
    tally repeated = (12,12,0) ∧ score repeated = 36 ∧
    tally different = (12,0,12) ∧ score different = 36 := by decide +kernel

/-- Auch zwei hohe Teilwerte über alle Schaltungen hinweg können
vollständig aus verschiedenen Schaltungen stammen. Bei 24 Schaltungen
erzwingen erst mehr als 864 Gesamtpunkte mindestens einen individuellen
Erfolg in beiden Teilvergleichen. -/
def succeeds (r : Rule) :=
  decide (12 < hits r .a singles + hits r .d doubles ∧
          12 < hits r .a singles + hits r .d mixed)

theorem cohort_bound (rs : List Rule) :
    (rs.map score).sum ≤ 36 * rs.length + 12 * rs.countP succeeds := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    obtain ⟨le,_,both⟩ := score_bounds r
    rw [List.map_cons,List.sum_cons,List.length_cons,List.countP_cons]
    by_cases ok : succeeds r
    · simp [ok]
      omega
    · have small : score r ≤ 36 := Nat.le_of_not_gt fun h => ok (decide_eq_true (both h))
      simp [ok]
      omega

theorem aggregate_counterexample :
    let rs := List.replicate 12 repeated ++ List.replicate 12 different
    rs.length = 24 ∧ rs.countP succeeds = 0 ∧ (rs.map score).sum = 864 ∧
    (rs.map fun r => hits r .a singles + hits r .d doubles).sum = 432 ∧
    (rs.map fun r => hits r .a singles + hits r .d mixed).sum = 432 := by
  decide +kernel

/-- Eine reine Belegungsregel erreicht alle Punkte. Sie ignoriert
bereits eine vierte Spalte. Eine neue Darstellung mit einer weiteren
Lücke kann damit trotz unveränderter Zeichenfolge scheitern. -/
def majority : Rule
  | x :: y :: z :: _ =>
    if (x != ' ' && y != ' ') || (x != ' ' && z != ' ') || (y != ' ' && z != ' ')
      then some .d else some .a
  | _ => none

theorem finite_test :
    score majority = 48 ∧ majority ['e',' ','i'] = some .d ∧
    majority ['e',' ',' ','i'] = some .a := by decide +kernel

/-! Direkte Vergleiche. Aus jedem Paar werden zwei Einzelbilder durch
Löschen je eines der beiden Buchstaben gebildet. Der verbleibende
Buchstabe behält seine Spalte. Jedes Bild kommt in seiner Teilgruppe
genau zweimal vor.
-/
abbrev Contrast := Cue × Cue

def additions (x y : Char) : List Contrast :=
  [([x,' ',' '],[x,y,' ']), ([' ',y,' '],[x,y,' ']),
   ([x,' ',' '],[x,' ',y]), ([' ',' ',y],[x,' ',y]),
   ([' ',x,' '],[' ',x,y]), ([' ',' ',y],[' ',x,y])]

def equalPairs := letters.flatMap fun x => additions x x
def mixedPairs := cycle.flatMap fun (x,y) => additions x y

def covers (pairs : List Cue) (tests : List Contrast) :=
  tests.length = 24 ∧ (tests.map Prod.fst).Perm (singles ++ singles) ∧
  (tests.map Prod.snd).Perm (pairs ++ pairs)

theorem coverage : covers doubles equalPairs ∧ covers mixed mixedPairs := by
  unfold covers
  decide +kernel

def together (r : Rule) (tests : List Contrast) :=
  tests.countP fun t => r t.1 == some Key.a && r t.2 == some Key.d

def missed (r : Rule) (tests : List Contrast) :=
  tests.countP fun t => r t.1 != some Key.a && r t.2 != some Key.d

private theorem account (r : Rule) (tests : List Contrast) :
    hits r .a (tests.map Prod.fst) + hits r .d (tests.map Prod.snd) + missed r tests =
      tests.length + together r tests := by
  induction tests with
  | nil => rfl
  | cons t ts ih =>
    simp only [hits,missed,together,List.map_cons,List.countP_cons,List.length_cons,
      List.countP_map] at ih ⊢
    by_cases ha : r t.1 = some .a <;> by_cases hd : r t.2 = some .d <;> simp [ha,hd] <;> omega

theorem paired (r : Rule) (tests : List Contrast) (pairs : List Cue) (h : covers pairs tests) :
    2 * (hits r .a singles + hits r .d pairs) + missed r tests = 24 + together r tests := by
  have eq := account r tests
  unfold hits at *
  rw [h.1,h.2.1.countP_eq,h.2.2.countP_eq,List.countP_append,List.countP_append] at eq
  omega

/-- Der Vorsprung über 24 Punkte entspricht genau der halben Differenz
zwischen beidseitigen Treffern und beidseitigen Fehlern über alle 48
direkten Vergleiche. Stille ist auf einem bewerteten Bild ein Fehler. -/
theorem paired_total (r : Rule) :
    let tests := equalPairs ++ mixedPairs
    2 * score r + missed r tests = 48 + together r tests ∧
    (24 < score r ↔ missed r tests < together r tests) := by
  intro tests
  have e := paired r _ _ coverage.1
  have m := paired r _ _ coverage.2
  simp only [score,points,tests,together,missed,List.countP_append] at e m ⊢
  omega

/-- Der Vergleich von Doppel- mit Mischpaar lässt das erste Zeichen
und beide belegten Positionen unverändert. Bei gleicher Trefferzahl
können sich Gewinne und Verluste genau aufheben. -/
def replaceSecond := doubles.zip mixed

theorem matched :
    replaceSecond.map Prod.fst = doubles ∧ replaceSecond.map Prod.snd = mixed ∧
    ∀ t ∈ replaceSecond,
      t.1.map (· != ' ') = t.2.map (· != ' ') ∧
      (t.1.filter (· != ' ')).head? = (t.2.filter (· != ' ')).head? ∧ t.1 ≠ t.2 := by
  decide +kernel

def onlyLeft (r : Rule) (xs : List Contrast) :=
  xs.countP fun t => r t.1 == some Key.d && r t.2 != some Key.d

def onlyRight (r : Rule) (xs : List Contrast) :=
  xs.countP fun t => r t.1 != some Key.d && r t.2 == some Key.d

theorem pair_gap (r : Rule) :
    hits r .d doubles + onlyRight r replaceSecond = hits r .d mixed + onlyLeft r replaceSecond := by
  have eq (xs : List Contrast) :
      hits r .d (xs.map Prod.fst) + onlyRight r xs =
        hits r .d (xs.map Prod.snd) + onlyLeft r xs := by
    induction xs with
    | nil => rfl
    | cons t ts ih =>
      simp only [hits,onlyLeft,onlyRight,List.map_cons,List.countP_cons,List.countP_map] at ih ⊢
      by_cases a : r t.1 = some .d <;> by_cases b : r t.2 = some .d <;> simp [a,b] <;> omega
  have result := eq replaceSecond
  rw [matched.1,matched.2.1] at result
  exact result

def looksLikeE : Rule := fun c =>
  if (c.filter (· != ' ')).getLast? = some 'e' then some .d else some .a

theorem masked_changes :
    hits looksLikeE .d doubles = 3 ∧ hits looksLikeE .d mixed = 3 ∧
    onlyLeft looksLikeE replaceSecond = 3 ∧ onlyRight looksLikeE replaceSecond = 3 := by
  decide +kernel

/-! Die beiden Durchgänge in H sind durch eine ganze Runde getrennt.
Der Partner verwendet je Reiz nur die sichtbare erste Antwort. -/
def train : List Cue :=
  [['g',' ',' '],['g','l',' '],[' ','l',' '],['l',' ','g'],[' ',' ','g'],[' ','g','l'],
   ['l',' ',' '],['l','g',' '],[' ','g',' '],['g',' ','l'],[' ',' ','l'],[' ','l','g']]

inductive Arm | D | L | H | N | F deriving DecidableEq

def target (c : Cue) : Key := if c.count ' ' = 2 then .a else .d

def showKey (a : Arm) (second : Bool) (first : Rule) (c : Cue) : Reply :=
  match a with
  | .D | .L => some (target c)
  | .H => if second ∧ first c ≠ some (target c) then some (target c) else none
  | .N | .F => none

def course (a : Arm) (first : Rule) : List (Option Cue × Reply) :=
  if a = .F then List.replicate 24 (none,none)
  else [false,true].flatMap fun second => train.map fun c => (some c,showKey a second first c)

def examples (a : Arm) (first : Rule) := (course a first).countP fun t => t.2.isSome

theorem schedule (first : Rule) (a : Arm) :
    (course a first).length = 24 ∧ course .D first = course .L first ∧
    examples .D first = 24 ∧ examples .L first = 24 ∧
    examples .N first = 0 ∧ examples .F first = 0 ∧
    (course .H first).take 12 = (course .N first).take 12 := by
  cases a <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem corrections (first : Rule) (c : Cue) :
    showKey .H false first c = none ∧
    (showKey .H true first c = some (target c) ↔ first c ≠ some (target c)) ∧
    (first c = none → showKey .H true first c = some (target c)) := by
  simp [showKey]
  grind

/-- Die Zahl der vorgeführten Beispiele bildet genau die Fehlerzahl
im ersten Durchgang ab. Eine richtige Antwort bei der Vorführung
erzwingt keine richtige Antwort auf dem späteren Prüfblatt. -/
theorem adaptive_dose (first : Rule) :
    examples .H first + (train.countP fun c => first c == some (target c)) = 12 := by
  let indicator := fun c => first c == some (target c)
  have noHint : ((fun t : Option Cue × Reply => t.2.isSome) ∘
      (fun c => (some c,showKey .H false first c))) = (fun _ => false) := by
    funext c
    rfl
  have hint : ((fun t : Option Cue × Reply => t.2.isSome) ∘
      (fun c => (some c,showKey .H true first c))) = (fun c => !indicator c) := by
    funext c
    by_cases h : first c = some (target c) <;> simp [showKey,indicator,h]
  simp only [examples,course,reduceCtorEq,ite_false,List.flatMap_cons,List.flatMap_nil,
    List.countP_append,List.countP_map,noHint,hint,List.countP_nil]
  have total (xs : List Cue) :
      xs.countP (fun c => !indicator c) + xs.countP indicator = xs.length := by
    induction xs with
    | nil => rfl
    | cons c cs ih => cases h : indicator c <;> simp [h] <;> omega
  change _ + (_ + 0) + train.countP indicator = train.length
  simpa using total train

def imitate (shown : Reply) : Reply := shown

theorem aided_only (c : Cue) :
    let first : Rule := fun _ => none
    imitate (showKey .H true first c) = some (target c) ∧ imitate none ≠ some (target c) := by
  simp [showKey,imitate]

/-! Modellzeit in Mikrosekunden gemäß examples/echo/lesson.rs und
examples/echo.rs. Ein Eingang braucht je Verbindung 10 µs. Die
Zeitprüfung setzt den jeweiligen Impuls und den vorhandenen Weg
voraus. Die Ankunft der Kopie gilt nur bei eigener Tastenwahl.
Es wird keine Aussage über die Stärke des Motorpotentials getroffen.
-/
def arrival (t : Nat) (viaField : Bool) := t + if viaField then 20 else 10
abbrev eligible (t : Nat) := t < 730 ∧ 730 < t + 800

theorem timing (lag : Nat) (distance : lag = 300 ∨ lag = 600) (viaField : Bool) :
    let cue := 600 - lag
    let early := arrival cue viaField
    let late := arrival 600 viaField
    early + lag = late ∧ late ≤ 620 ∧ 620 < 720 ∧ arrival 720 false = 730 ∧
    730 - early = lag + (if viaField then 110 else 120) ∧
    eligible early ∧ eligible late ∧ ¬ eligible (arrival 8000 viaField) ∧
    600 < cue + 1000 := by
  rcases distance with rfl|rfl <;> cases viaField <;> decide

/-- Ein früher direkt ausgelöster Sensor bleibt an beiden möglichen
Abständen beim Beispiel noch refraktär. Der doppelte Abstand verlängert
die Zeit vom frühen Motorsignal bis zur Auslese genau um 300 µs. -/
theorem longer (viaField : Bool) :
    620 - arrival 0 viaField = (620 - arrival 300 viaField) + 300 ∧
    600 < 0 + 1000 ∧ 600 < 300 + 1000 := by cases viaField <;> decide

def widths := [4096,32768,65536,131072]
def configurations :=
  widths.flatMap fun width =>
    [101,102,103].flatMap fun wiring => [7811,7813].map fun seed => (width,wiring,seed)

/-- Die aufgezeichneten Gäste sind bereits in den 24 Konfigurationen
enthalten. Die Summe ist eine Zählung und keine Unabhängigkeitsannahme. -/
theorem scale :
    widths.map (· + 1156) = [5252,33924,66692,132228] ∧
    configurations.Nodup ∧ configurations.length = 24 ∧
    ((65536,101,7811) ∈ configurations ∧ (65536,101,7813) ∈ configurations) ∧
    8 + train.length + singles.length + doubles.length + mixed.length + 24 = 80 ∧
    train.Nodup ∧ configurations.length * 48 = 1152 ∧
    configurations.length * 24 = 576 := by decide +kernel

end Research.EchoSpan
