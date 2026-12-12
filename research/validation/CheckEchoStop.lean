import Std

/-! E9f. Die Stoppregel wird an einer gegebenen Unterrichtsfolge geprüft.
Die Bezeichnungen gehören zum externen Protokoll. Erste Antworten sind
immer ohne Zeichen und ohne Beispiel. Eine ausgebliebene Taste zählt als
Fehlversuch. Die adaptive Zahl von Vorführungen kann den Zeitverbrauch
und die späteren Antworten beeinflussen. Die Regeln des Tutors beschreibt
CheckEchoRepeat.lean. Der Stopp entspricht Mastery.first in
NERVA_Modell/research/echo/stop.py.
-/
namespace Research.EchoStop

inductive Cue | trailing | both | leading deriving DecidableEq
inductive Key | a | d deriving DecidableEq
inductive Mark | p | q deriving DecidableEq
abbrev Reply := Option Key
abbrev Attempt := Cue × Reply

def target : Cue → Key | .both => .d | _ => .a

inductive Event
  | first (cue : Cue) (answer : Reply)
  | demo (cue : Cue) (mark : Mark) (answer : Reply)
  | retry (cue : Cue) (mark : Mark) (answer : Reply)
  | blind (image : String) (answer : Reply)

/-- Eine Vorführung oder Wiederholung verbraucht ein Lernfenster ohne
neuen Nachweis. Blindproben liegen außerhalb des Lernbudgets. -/
abbrev Tick := Option Attempt

def tick : Event → Option Tick
  | .first c a => some (some (c,a))
  | .demo .. | .retry .. => some none
  | .blind .. => none

def correct (a : Attempt) := a.2 == some (target a.1)

def update (seen : List Cue) : Tick → List Cue
  | none => seen
  | some a => if correct a then a.1 :: seen else []

def evidence (xs : List Tick) := xs.foldl update []

/-- Alle drei Anzeigen müssen vorkommen. Eine Wiederholung von xx
kann den fehlenden zweiten Ort des Einzelzeichens nicht ersetzen. -/
def complete (seen : List Cue) :=
  seen.contains .trailing && seen.contains .both && seen.contains .leading

theorem reset (past rest : List Tick) (c : Cue) (a : Reply) (bad : a ≠ some (target c)) :
    evidence (past ++ some (c,a) :: rest) = evidence rest := by
  simp [evidence,List.foldl_append,update,correct,bad]

/-- Rückwärts gelesen sind genau die richtigen Erstantworten bis zum
ersten Fehler nachweisbar. Der Fehler selbst gehört nicht mehr dazu. -/
def streak (xs : List Tick) := (xs.filterMap id).reverse.takeWhile correct

theorem evidence_iff_streak (xs : List Tick) :
    evidence xs = (streak xs).map Prod.fst := by
  suffices aux : ∀ ys : List Tick, evidence ys.reverse = (streak ys.reverse).map Prod.fst by
    simpa using aux xs.reverse
  intro ys
  induction ys with
  | nil => rfl
  | cons item ys ih =>
    unfold evidence streak at *
    cases item with
    | none => simp [List.reverse_cons,List.foldl_append,update,ih]
    | some a =>
      cases h : correct a <;>
        simp [List.reverse_cons,List.foldl_append,update,h,ih]

theorem same_firsts (xs ys : List Tick) (h : xs.filterMap id = ys.filterMap id) :
    evidence xs = evidence ys := by
  rw [evidence_iff_streak,evidence_iff_streak]
  simp [streak,h]

theorem three_needed (seen : List Cue) (h : complete seen = true) : 3 ≤ seen.length := by
  match seen with
  | [] => contradiction
  | [c] => cases c <;> contradiction
  | [c,d] => cases c <;> cases d <;> contradiction
  | _ :: _ :: _ :: _ => simp

theorem minimum (xs : List Tick) (h : complete (evidence xs) = true) :
    3 ≤ (streak xs).length ∧ (streak xs).length ≤ xs.length := by
  have enough := three_needed _ h
  rw [evidence_iff_streak,List.length_map] at enough
  have short := (List.takeWhile_sublist (l := (xs.filterMap id).reverse) correct).length_le
  rw [List.length_reverse] at short
  exact ⟨enough,Nat.le_trans short (List.length_filterMap_le _ _)⟩

/-- Zähle bis zum ersten erfüllten Kriterium oder bis zum Ende der Liste. -/
def used (seen : List Cue) : List Tick → Nat
  | [] => 0
  | item :: xs => if complete seen then 0 else used (update seen item) xs + 1

theorem earliest (xs : List Tick) (seen : List Cue) :
    used seen xs ≤ xs.length ∧
    (∀ i < used seen xs, complete ((xs.take i).foldl update seen) = false) ∧
    (used seen xs < xs.length → complete ((xs.take (used seen xs)).foldl update seen) = true) := by
  induction xs generalizing seen with
  | nil => simp [used]
  | cons item xs ih =>
    by_cases already : complete seen = true
    · simp [used,already]
    obtain ⟨bound,before,atEnd⟩ := ih (update seen item)
    rw [used,ite_eq_right already,List.length_cons]
    refine ⟨by omega,?_,?_⟩
    · rintro (_|i) early
      · simpa using already
      · simpa using before i (by omega)
    · intro early
      simpa using atEnd (by omega)

/-- Hat ein gemeinsamer Anfang das Ziel erreicht, können spätere
Lernfenster aus L den Zeitpunkt in S nicht mehr verschieben. Dass die
tatsächlichen Folgen bis dahin übereinstimmen, ist separat zu prüfen. -/
theorem prefix_stable (past rest : List Tick) (seen : List Cue)
    (met : complete (past.foldl update seen) = true) :
    used seen (past ++ rest) = used seen past := by
  induction past generalizing seen with
  | nil =>
    cases rest with
    | nil => rfl
    | cons x xs =>
      change complete seen = true at met
      simp [used,met]
  | cons x xs ih =>
    simp only [List.cons_append,used]
    rw [ih (update seen x) met]

def training (log : List Event) := (log.filterMap tick).take 48

/-- Die zweite Komponente unterscheidet Erfolg im letzten verfügbaren
Fenster von einem Ende allein durch das Budget. -/
def outcome (log : List Event) : Nat × Bool :=
  let xs := training log
  let n := used [] xs
  (n,complete (evidence (xs.take n)))

/-- Die Obergrenze gilt auch für unterbrochene Protokolle. Ein Ende
ohne Erfolg wird erst bei vollständig verfügbarem Budget von 48
Lernfenstern als Ausschöpfung des Budgets gewertet. -/
theorem budget (log : List Event) :
    let n := (outcome log).1
    let success := (outcome log).2
    let xs := training log
    n ≤ 48 ∧ (∀ i < n, complete (evidence (xs.take i)) = false) ∧
    (success = true → 3 ≤ (streak (xs.take n)).length ∧ 3 ≤ n) ∧
    (n < xs.length → success = true) ∧
    (success = false → 48 ≤ (log.filterMap tick).length → n = 48) := by
  have len : (training log).length = min 48 (log.filterMap tick).length := List.length_take
  obtain ⟨bound,before,hit⟩ := earliest (training log) []
  simp only [outcome]
  refine ⟨?_,before,?_,hit,?_⟩
  · omega
  · intro met
    obtain ⟨enough,short⟩ := minimum _ met
    rw [List.length_take] at short
    exact ⟨enough,by omega⟩
  · intro miss long
    have h : ¬used [] (training log) < (training log).length := by
      intro early
      unfold evidence at miss
      rw [hit early] at miss
      contradiction
    omega

theorem blind_ignored (past rest : List Event) (image : String) (a : Reply) :
    outcome (past ++ Event.blind image a :: rest) = outcome (past ++ rest) := by
  simp [outcome,training,List.filterMap_cons,tick]

/-- Ein Austausch der Hilfsfenster bei gleicher Länge und sonst gleicher
Antwortfolge ändert weder die Nachweise noch den berechneten Stopp.
Wie das Netz nach dem Austausch tatsächlich reagiert, bleibt offen. -/
theorem feedback_ignored (past rest : List Event) (c : Cue) (firstMark nextMark : Mark) (a b : Reply) :
    outcome (past ++ Event.demo c firstMark a :: rest) =
    outcome (past ++ Event.retry c nextMark b :: rest) := by
  simp [outcome,training,tick]

/-- Nur eine richtige Erstantwort kann das Kriterium erstmals erfüllen. -/
theorem decisive {past : List Tick} {t : Tick}
    (before : complete (evidence past) = false)
    (after : complete (evidence (past ++ [t])) = true) :
    ∃ c, t = some (c,some (target c)) := by
  unfold evidence at before after
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at after
  rcases t with _|⟨c,answer⟩
  · rw [update,before] at after
    contradiction
  by_cases ok : answer = some (target c)
  · exact ⟨c,by rw [ok]⟩
  simp [update,correct,ok,complete] at after

def cue (i : Nat) : Cue := match i % 4 with
  | 0 => .trailing
  | 2 => .leading
  | _ => .both

def hit (i : Nat) := Event.first (cue i) (some (target (cue i)))

/-- Im Zyklus x mit folgender Leerstelle, xx, x mit führender Leerstelle,
xx reichen drei richtige Erstantworten genau bei Beginn mit einem
Einzelzeichen. Nach Beginn mit xx ist die dritte Anzeige erneut xx. -/
theorem perfect_run (i : Nat) :
    outcome [hit i,hit (i+1),hit (i+2),hit (i+3)] =
      (if i % 2 = 0 then 3 else 4,true) := by
  have split : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  have shift (j : Nat) : cue (i+j) = cue (i%4+j) := by
    unfold cue
    rw [show (i+j)%4 = (i%4+j)%4 by omega]
  have zero : cue i = cue (i%4) := by simp [cue]
  unfold hit
  rw [shift 1, shift 2, shift 3, zero, show i%2 = (i%4)%2 by omega]
  rcases split with h|h|h|h <;> rw [h] <;> rfl

/-! Synthetische Folge nach der Dosisregel von P. Die ersten 14 Gruppen
beginnen mit Stille. Auf jede Vorführung folgt die richtige Handlung,
die Wiederholung misslingt in den ersten drei Gruppen. So verdoppelt
sich die Dosis beim nächsten Besuch jeder Anzeige genau einmal.
-/
def failedGroup (i : Nat) : List Event :=
  let c := cue i
  let a := some (target c)
  let extra := if i = 3 ∨ i = 4 ∨ i = 6 then [Event.demo c .p a] else []
  [.first c none,.demo c .q a] ++ extra ++ [.retry c .p (if i < 3 then none else a)]

def late := (List.range 14).flatMap failedGroup ++ [hit 14,hit 15]

theorem boundary :
    late.length = 47 ∧ outcome (late ++ [hit 16]) = (48,true) ∧
    outcome (late ++ [.first (cue 16) none]) = (48,false) ∧
    outcome (late ++ [.first (cue 16) (some .d)]) = (48,false) := by decide +kernel

/-- K und L können bei gleicher bisheriger Geschichte verschiedene
nächste Anzeigen haben. Nach der Fehlwahl in Fenster 31 bleibt in K
nur noch die Wiederholung. In L passt mindestens eine Vorführung. -/
theorem shorter_budget (dose : Nat) (h : 1 ≤ dose) :
    min dose (32 - 31 - 1) = 0 ∧ 1 ≤ min dose (48 - 31 - 1) := by omega

/-! Ein Gegenbeispiel zur Übertragung. Die Antworttabelle kennt alle
drei Übungsbilder. Für die neuen Bilder reagiert sie bei einem Zeichen
mit d und bei zwei Zeichen mit a. Die Tabelle ist eine mathematische
Konstruktion und keine gemessene neuronale Strategie.
-/
def glyphs := ["h","j","r","t"]
def newTasks : List (String × Key) :=
  glyphs.flatMap fun x => [(x,.a),(x ++ " ",.a),(" " ++ x,.a)] ++
    glyphs.map (fun y => (x ++ y,.d))

def display : Cue → String
  | .trailing => "x "
  | .leading => " x"
  | .both => "xx"

def reader (image : String) : Key :=
  if image = "xx" then .d
  else if image = "x " ∨ image = " x" then .a
  else if (image.toList.filter (· != ' ')).length = 1 then .d else .a

theorem no_transfer :
    let responses := [Cue.trailing,.both,.leading].map fun c =>
      Event.first c (some (reader (display c)))
    outcome responses = (3,true) ∧
    (∀ c : Cue, reader (display c) = target c) ∧
    newTasks.length = 28 ∧ (newTasks.map Prod.fst).Nodup ∧
    (∀ c : Cue, display c ∉ newTasks.map Prod.fst) ∧
    newTasks.countP (fun p => reader p.1 == p.2) = 0 ∧
    newTasks.countP (fun p => p.2 == .d) = 16 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · intro c
    cases c <;> decide
  · decide +kernel
  · decide +kernel
  · intro c
    cases c <;> decide +kernel
  all_goals decide +kernel

end Research.EchoStop
