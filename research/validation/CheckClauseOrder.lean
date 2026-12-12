import Std

/-!
H166. Die Auswertung betrachtet einen festen Buchstaben und einen
festen Lernstand. s bedeutet „Please steht im zweiten Satz“, v bedeutet
„copy kommt vor wait“. Die vier Kombinationen haben gleiches Gewicht.
Die Faktoren und die Sollwerte dienen allein der nachträglichen Prüfung.
-/
namespace Research.ClauseOrder

def text : Bool → Bool → String
  | false, true  => "Please copy. Do not wait."  -- 34
  | false, false => "Please wait. Do not copy."  -- 35
  | true,  false => "Do not wait. Please copy."  -- 36
  | true,  true  => "Do not copy. Please wait."  -- 37

def kopieren (s v : Bool) := xor s v

theorem auftraege :
    kopieren false true = true ∧ kopieren false false = false ∧
    kopieren true false = true ∧ kopieren true true = false := by decide

/-- Alle Texte haben dieselben Zeichen einschließlich Leerzeichen und
Punkten. Die Aussage bezieht sich auf Zeichenzahlen, nicht auf Pixel. -/
theorem zeichen (s v : Bool) :
    (text s v).length = 25 ∧
    ∀ c : Char, (text s v).toList.count c = (text false true).toList.count c := by
  constructor
  · cases s <;> cases v <;> decide +kernel
  · apply List.perm_iff_count.mp
    cases s <;> cases v <;> decide +kernel

/-- Nur die vier freigegebenen Fenster zählen. Die Prüfstelle meldet,
ob das Endbild mit dem Bild der Vorlage übereinstimmt. -/
structure Versuch (K : Type) where
  wahl : Fin 4 → Option K
  sichtbar : Bool

variable {K : Type}

def tasten (x : Versuch K) := (List.ofFn x.wahl).filterMap id
def aktiv (x : Versuch K) := !(tasten x).isEmpty

def treffer [DecidableEq K] (k : K) (s v : Bool) (x : Versuch K) : Nat :=
  if kopieren s v then
    if tasten x = [k] ∧ x.sichtbar = true then 1 else 0
  else
    if tasten x = [] then 1 else 0

def vier (f : Bool → Bool → Nat) :=
  f false true + f false false + f true false + f true true

def punkte [DecidableEq K] (k : K) (x : Bool → Bool → Versuch K) :=
  vier fun s v => treffer k s v (x s v)

def passend (a : Bool → Bool → Bool) :=
  vier fun s v => if a s v = kopieren s v then 1 else 0

/-- Bereits die schwächere Prüfung „irgendeine Taste oder vier Pausen“
liefert eine obere Schranke für die Zahl richtiger Versuche. -/
theorem notwendig [DecidableEq K] (k : K) (x : Bool → Bool → Versuch K) :
    punkte k x ≤ passend (fun s v => aktiv (x s v)) := by
  have h (s v : Bool) :
      treffer k s v (x s v) ≤ if aktiv (x s v) = kopieren s v then 1 else 0 := by
    unfold treffer aktiv
    cases kopieren s v <;> cases tasten (x s v) <;> simp
    split <;> decide
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _ _) (h _ _)) (h _ _)) (h _ _)

/-- Auch die Regel „letztes Verb“ hängt allein von v ab.
Die Antwort darf für jeden vorgeführten Buchstaben anders ausfallen. -/
theorem ein_faktor [DecidableEq K] (k : K) (x : Bool → Bool → Versuch K)
    (f : Bool → Bool)
    (h : (∀ s v, aktiv (x s v) = f s) ∨ (∀ s v, aktiv (x s v) = f v)) :
    punkte k x ≤ 2 := by
  apply Nat.le_trans (notwendig k x)
  rcases h with h | h <;> simp only [passend, vier, h] <;>
    cases f false <;> cases f true <;> decide

/-- Auch beliebig verarbeitete Häufigkeiten der Zeichen liefern
für die vier Texte dieselbe Entscheidung über Aktivität. -/
theorem haeufigkeit [DecidableEq K] (k : K) (x : Bool → Bool → Versuch K)
    (f : (Char → Nat) → Bool)
    (h : ∀ s v, aktiv (x s v) = f (fun c => (text s v).toList.count c)) :
    punkte k x ≤ 2 := by
  apply ein_faktor k x (fun _ => f (fun c => (text false true).toList.count c))
  left
  intro s v
  exact (h s v).trans (congrArg f (funext (zeichen s v).2))

/-- Bei vier Treffern muss der Wert für „copy zuerst“ die Richtung
wechseln, sobald Please die Seite wechselt. Gleichheit mit θ aktiviert.
Die ganzzahlige Lücke beträgt in der Summe mindestens zwei Einheiten. -/
theorem wechsel [DecidableEq K] (k : K) (x : Bool → Bool → Versuch K)
    (d : Bool → Bool → Int) (θ : Int)
    (h : ∀ s v, aktiv (x s v) = decide (θ ≤ d s v)) (gut : 4 ≤ punkte k x) :
    d false false < d false true ∧ d true true < d true false ∧
    d false true + d true false ≥ d false false + d true true + 2 := by
  have g := Nat.le_trans gut (notwendig k x)
  simp only [passend, vier, h, kopieren, Bool.false_xor, Bool.true_xor,
             Bool.not_false, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not] at g
  split at g <;> split at g <;> split at g <;> split at g <;> omega

/-- Keine Addition zweier beliebiger Einzelbeiträge mit fester
Schwelle löst alle vier Aufträge. Ein gemeinsamer Beitrag beider
Faktoren oder ein weiterer Eingang fällt nicht unter diese Annahme. -/
theorem additiv [DecidableEq K] (k : K) (x : Bool → Bool → Versuch K)
    (a b : Bool → Int) (θ : Int)
    (h : ∀ s v, aktiv (x s v) = decide (θ ≤ a s + b v)) :
    punkte k x ≤ 3 := by
  apply Nat.le_of_not_gt
  intro g
  have w := wechsel k x (fun s v => a s + b v) θ h (by omega)
  omega

/-- Die additive Schranke für das Aktivitätsmuster ist scharf. -/
theorem drei :
    let a := fun s : Bool => if s then (1 : Int) else 0
    passend (fun s v => decide (1 ≤ a s + a v)) = 3 := by decide

/-- Selbst bei perfektem Aktivitätsmuster bleiben beide Antworten auf
einen weiteren Text mit der Viererprobe vereinbar. Der Test kann
allein kein allgemeines Sprachverständnis belegen. -/
theorem offen (neu : String) (frisch : ∀ s v, neu ≠ text s v) (b : Bool) :
    ∃ f : String → Bool, (∀ s v, f (text s v) = kopieren s v) ∧ f neu = b := by
  let g := fun t => t == text false true || t == text true false
  refine ⟨fun t => if neu = t then b else g t, ?_, by simp⟩
  intro s v
  simp only [frisch, ↓reduceIte, g]
  cases s <;> cases v <;> decide +kernel

end Research.ClauseOrder
