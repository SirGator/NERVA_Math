import Std

/-! E11. Die externe Auswertung sieht Aufgaben und physische Antworten.
Eine fehlende Antwort zählt bei einer bewerteten Aufgabe als Fehler.
Die hier gezählten Fenster messen die Länge des Unterrichts in Schritten.
Weder gleiche Rechnerlaufzeit noch identische neuronale Entwicklungen
folgen daraus. Die Aussagen über die Pläne setzen die protokollgetreue
Durchführung voraus.
-/
namespace Research.EchoContrast

inductive Key | a | d deriving DecidableEq
abbrev Reply := Option Key
abbrev Cue := List Char
abbrev Task := Cue × Key
abbrev Answers := Cue → Reply

def training : List Task :=
  [(['g',' '],.a), (['g','l'],.d), ([' ','l'],.a), (['l','g'],.d),
   (['l',' '],.a), (['g','g'],.d), ([' ','g'],.a), (['l','l'],.d)]

/-- Die Antworttabelle hält pro Übungsaufgabe nur die beobachtete erste
Wahl fest. Die weiteren sechs Entscheidungen gehen in die Regel nicht ein. -/
def needs (k : Key) (first : Reply) : Bool := first != some k

def adaptive (first : Answers) : List Bool :=
  training.map fun (c,k) => needs k (first c)

abbrev Frame := Option Cue × Reply

def block (t : Task) (on : Bool) : List Frame :=
  let alone := (some t.1, none)
  let middle := (some t.1, if on then some t.2 else none)
  [alone,middle,middle,middle,middle,middle,alone]

theorem correction (t : Task) (first : Reply) :
    let on := needs t.2 first
    let frames := block t on
    (on = true ↔ first = none ∨ ∃ k, first = some k ∧ k ≠ t.2) ∧
    frames.head? = some (some t.1,none) ∧ frames.getLast? = some (some t.1,none) ∧
    frames.map Prod.fst = List.replicate 7 (some t.1) ∧
    (frames.map Prod.snd).count (some t.2) = (if first = some t.2 then 0 else 5) := by
  rcases t with ⟨cue,k⟩
  cases k <;> rcases first with _|(_|_) <;> simp [block,needs,List.replicate_succ]

def teach (xs : List (Task × Bool)) : List Frame :=
  xs.flatMap fun (t,on) => block t on

def run (plan : List Bool) := teach (training.zip plan)
def always := List.replicate 8 true
def never := List.replicate 8 false
def free : List Frame := List.replicate 56 (none,none)
def examples (fs : List Frame) := fs.countP fun f => f.2.isSome
def forKey (k : Key) (fs : List Frame) := fs.countP fun f => f.2 == some k

/-- Jedes gesetzte Bit steht für fünf korrekte Beispiele der jeweiligen
Aufgabe. Die verfügbare Zahl von Entscheidungen bleibt unverändert. -/
theorem counts (xs : List (Task × Bool)) (k : Key) :
    (teach xs).length = 7 * xs.length ∧
    examples (teach xs) = 5 * xs.countP Prod.snd ∧
    forKey k (teach xs) = 5 * xs.countP (fun p => p.2 && p.1.2 == k) := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p xs ih =>
    rcases p with ⟨⟨cue,target⟩,on⟩
    obtain ⟨len,total,chosen⟩ := ih
    simp only [teach,examples,forKey] at len total chosen
    simp only [teach,examples,forKey,List.flatMap_cons,List.length_append,len,
      List.countP_append,total,chosen]
    cases on <;> cases target <;> cases k <;> simp [block] <;> omega

theorem fixed_arms :
    (run always).length = 56 ∧ examples (run always) = 40 ∧
    (run never).length = 56 ∧ examples (run never) = 0 ∧
    free.length = 56 ∧ examples free = 0 ∧
    (run never).all (fun f => f.1.isSome) ∧ free.all (fun f => f.1.isNone) := by
  decide +kernel

/-- Der achte Schalter aus A steuert den ersten Block in R.
Der aktuelle Reiz bestimmt auch dort die vorgeführte Taste. -/
def shifted (plan : List Bool) := plan.rotateRight 1

private theorem eight (xs : List Bool) (n : xs.length = 8) :
    ∃ a b c d e f g h, xs = [a,b,c,d,e,f,g,h] := by
  iterate 8
    obtain ⟨_,xs,rfl⟩ := List.exists_cons_of_length_pos (show 0 < xs.length by omega)
    rw [List.length_cons] at n
  cases xs <;> simp_all

theorem shift_fixed (xs : List Bool) (n : xs.length = 8) :
    shifted xs = xs ↔ xs = always ∨ xs = never := by
  obtain ⟨a,b,c,d,e,f,g,h,rfl⟩ := eight xs n
  change [h,a,b,c,d,e,f,g] = [a,b,c,d,e,f,g,h] ↔ _
  simp only [always,never,List.replicate_succ,List.replicate_zero,List.cons.injEq]
  grind

/-- Bei alternierenden Zielen vertauscht die Rotation die Dosen der
beiden Zielklassen exakt. Nur bei gleicher Dosis beider Klassen in A
stimmen auch die Verteilungen auf die Tasten überein. -/
theorem shifted_doses (xs : List Bool) (n : xs.length = 8) :
    (run xs).length = 56 ∧ (run (shifted xs)).length = 56 ∧
    examples (run xs) = examples (run (shifted xs)) ∧
    forKey .a (run (shifted xs)) = forKey .d (run xs) ∧
    forKey .d (run (shifted xs)) = forKey .a (run xs) := by
  obtain ⟨a,b,c,d,e,f,g,h,rfl⟩ := eight xs n
  have rot : shifted [a,b,c,d,e,f,g,h] = [h,a,b,c,d,e,f,g] := rfl
  rw [rot]
  simp only [run,(counts _ .a).1,(counts _ .a).2.1,(counts _ .a).2.2,(counts _ .d).2.2]
  simp [training,List.countP_cons]
  omega

/-- P beginnt mit Schalter sieben und acht. Die vier möglichen
unveränderten Pläne umfassen auch die beiden konstanten Pläne. -/
def paired (plan : List Bool) := plan.rotateRight 2

theorem paired_fixed (xs : List Bool) (n : xs.length = 8) :
    paired xs = xs ↔ ∃ x y, xs = [x,y,x,y,x,y,x,y] := by
  obtain ⟨a,b,c,d,e,f,g,h,rfl⟩ := eight xs n
  change [g,h,a,b,c,d,e,f] = [a,b,c,d,e,f,g,h] ↔ _
  simp only [List.cons.injEq]
  constructor
  · intro eq
    exact ⟨a,b,by grind⟩
  · grind

theorem paired_doses (xs : List Bool) (n : xs.length = 8) :
    (run (paired xs)).length = 56 ∧
    examples (run (paired xs)) = examples (run xs) ∧
    ∀ k, forKey k (run (paired xs)) = forKey k (run xs) := by
  have twice : paired xs = shifted (shifted xs) ∧ (shifted xs).length = 8 := by
    obtain ⟨a,b,c,d,e,f,g,h,rfl⟩ := eight xs n
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,total,a,d⟩ := shifted_doses xs n
  obtain ⟨_,len,total',a',d'⟩ := shifted_doses (shifted xs) twice.2
  rw [twice.1]
  refine ⟨len,(total.trans total').symm,?_⟩
  rintro (_|_)
  · exact a'.trans d
  · exact d'.trans a

/-- Auch bei gleicher Verteilung auf beide Tasten können alle fünf
Beispiele für ein Mischpaar auf eine Verdopplung fallen. -/
theorem different_pair_type :
    let xs := [false,false,false,true,false,false,false,false]
    examples (run xs) = 5 ∧ examples (run (paired xs)) = 5 ∧
    (run xs).count (some ['l','g'],some .d) = 5 ∧
    (run (paired xs)).count (some ['g','g'],some .d) = 5 := by
  decide +kernel

theorem adaptive_budget (first : Answers) :
    let xs := adaptive first
    (run xs).length = 56 ∧ examples (run xs) = 5 * xs.count true ∧
    examples (run xs) ≤ 40 ∧ examples (run (shifted xs)) = examples (run xs) := by
  intro xs
  have n : xs.length = 8 := by simp [xs,adaptive,training]
  obtain ⟨len,_,eq,_⟩ := shifted_doses xs n
  have total : examples (run xs) = 5 * xs.count true := by
    rw [run,(counts _ .a).2.1]
    obtain ⟨a,b,c,d,e,f,g,h,eq⟩ := eight xs n
    rw [eq]
    simp [training,List.countP_cons,List.count_cons]
  have bound : xs.count true ≤ xs.length := List.count_le_length
  exact ⟨len,total,by omega,eq.symm⟩

/-- Stille bei jeder ersten Wahl ergibt denselben Plan wie D. Bei
durchgehender a-Wahl werden dagegen sämtliche Beispiele von d auf a
verlagert, obwohl A und R jeweils 20 Beispiele zeigen. -/
theorem extreme_cases :
    adaptive (fun _ => none) = always ∧
    let xs := adaptive (fun _ => some .a)
    forKey .d (run xs) = 20 ∧ forKey .a (run xs) = 0 ∧
    forKey .d (run (shifted xs)) = 0 ∧ forKey .a (run (shifted xs)) = 20 ∧
    shifted xs ≠ xs ∧ paired xs = xs := by
  decide +kernel

/-! Blindproben. Jedes Bild kommt nur einmal pro Prüfung vor. Die
Antworttabellen dürfen deshalb auch Ergebnisse einer verlaufsabhängigen
Prüfung festhalten. Nur die Schranken für konstante und positionsgebundene
Antworten setzen die jeweilige feste Regel voraus.
-/

def forms (g : Char) : List Task :=
  [([g],.a), ([g,' '],.a), ([' ',g],.a), ([g,g],.d)]

def transfer (gs : List Char) : List Task :=
  gs.flatMap forms ++ gs.flatMap fun g => (gs.filter (· != g)).map fun h => ([g,h],.d)

def fresh := transfer "cfns".toList
def earlier := transfer "hjrt".toList
def own : List Task := [(['a'],.a), (['d'],.d)]
def scored := fresh ++ earlier ++ training ++ own ++ forms 'x'
def displays := scored.map Prod.fst ++ [[' '],[' ',' ']]

/-- Die Einteilung bezieht sich auf den Inhalt. Zwei Leeranzeigen
werden weder als Fehler noch als Treffer gewertet. -/
theorem design :
    fresh.length = 28 ∧ earlier.length = 28 ∧ training.length = 8 ∧
    (fresh.countP fun t => t.2 == .a) = 12 ∧
    (fresh.countP fun t => t.2 == .d && t.1[0]? == t.1[1]?) = 4 ∧
    (fresh.countP fun t => t.2 == .d && t.1[0]? != t.1[1]?) = 12 ∧
    scored.length = 70 ∧ displays.length = 72 ∧ displays.Nodup := by
  decide +kernel

def correct (r : Answers) (t : Task) := r t.1 == some t.2
def hits (r : Answers) (ts : List Task) := ts.countP (correct r)
def gained (r s : Answers) (ts : List Task) :=
  ts.countP fun t => !correct r t && correct s t

/-- Derselbe Vergleich gilt zwischen Armen und zwischen Zeitpunkten.
Die umgekehrten Gewinne sind die Verluste des ursprünglichen Vergleichs. -/
theorem balance (r s : Answers) (ts : List Task) :
    hits s ts + gained s r ts = hits r ts + gained r s ts ∧
    (hits r ts < hits s ts ↔ gained s r ts < gained r s ts) := by
  suffices eq : hits s ts + gained s r ts = hits r ts + gained r s ts from ⟨eq,by omega⟩
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [hits,gained,List.countP_cons] at ih ⊢
    cases correct r t <;> cases correct s t <;> simp <;> omega

theorem constant_bound (x : Reply) :
    hits (fun _ => x) fresh ≤ 16 ∧ (hits (fun _ => x) fresh = 16 ↔ x = some .d) := by
  rcases x with _|(_|_) <;> decide +kernel

/-- Jedes Zeichen und jedes Leerzeichen verschiebt die Schreibmarke
um eine Spalte. Die vier kurzen Einzelreize lassen sich getrennt
beantworten. Die übrigen acht Einzelreize teilen ihre Endspalte mit
allen sechzehn Paaren. -/
theorem cursor_bound (p : Nat → Reply) :
    hits (fun c => p c.length) training ≤ 4 ∧
    hits (fun c => p c.length) fresh ≤ 20 ∧
    (hits (fun c => p c.length) fresh = 20 ↔ p 1 = some .a ∧ p 2 = some .d) := by
  let width (x y : Reply) : Answers := fun c => if c.length = 1 then x else y
  have reduce (ts : List Task) (short : ∀ t ∈ ts, t.1.length = 1 ∨ t.1.length = 2) :
      hits (fun c => p c.length) ts = hits (width (p 1) (p 2)) ts := by
    apply List.countP_congr
    intro t ht
    rcases short t ht with len|len <;> simp [width,correct,len]
  have bound (x y : Reply) :
      hits (width x y) training ≤ 4 ∧ hits (width x y) fresh ≤ 20 ∧
      (hits (width x y) fresh = 20 ↔ x = some .a ∧ y = some .d) := by
    rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> decide +kernel
  rw [reduce training (by decide +kernel),reduce fresh (by decide +kernel)]
  exact bound (p 1) (p 2)

/-! Die folgenden Tabellen sind synthetische Gegenbeispiele. -/

/-- Vier Nettotreffer mehr sind auch bei zwölf verlorenen Lösungen
und ohne jede Unterscheidung der Testbilder möglich. -/
theorem net_gain_with_losses :
    let r : Answers := fun _ => some .a
    let s : Answers := fun _ => some .d
    hits r fresh = 12 ∧ hits s fresh = 16 ∧
    gained r s fresh = 16 ∧ gained s r fresh = 12 := by decide +kernel

theorem tie_with_changes :
    let r : Answers := fun c => if c = ['c'] then some .a else none
    let s : Answers := fun c => if c = ['f'] then some .a else none
    hits r fresh = hits s fresh ∧ gained r s fresh = 1 ∧ gained s r fresh = 1 := by
  decide +kernel

/-- Eine reine Tabelle der acht Übungen korrigiert alle Fehler eines
zuvor stillen Antwortenden, ohne auf andere Formen zu übertragen. -/
theorem training_without_transfer :
    let r : Answers := fun _ => none
    let s : Answers := fun c => training.lookup c
    gained r s training = 8 ∧ hits s fresh = 0 ∧ hits s earlier = 0 := by
  decide +kernel

/-- Selbst ein fehlerloses Ergebnis kann auf einer Regel für die beiden
ersten Spalten beruhen. Ein Paar mit innerer Lücke wird hier verfehlt.
Für die beiden eigenen Tasten ist die Einzelanzeige d ein Sonderfall. -/
def twoCells : Answers
  | ['d'] => some .d
  | g :: h :: _ => if g = ' ' ∨ h = ' ' then some .a else some .d
  | _ => some .a

theorem finite_scope :
    hits twoCells scored = 70 ∧ twoCells ['c','f'] = some .d ∧
    twoCells ['c',' ','f'] = some .a ∧ ['c',' ','f'] ∉ displays := by
  decide +kernel

end Research.EchoContrast
