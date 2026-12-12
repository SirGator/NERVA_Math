import Std

/-! E10. Diese Auswertung verwendet nur sichtbare Tastenwirkungen und
Antworten auf dieselben zwei Einzelbilder. Die Begriffe beziehen sich
auf die Beobachtung einer Zuordnung. Sie machen keine Aussage über
Überzeugungen oder einen bestimmten neuronalen Lernvorgang.
-/
namespace Research.EchoRevision

inductive Key | a | d deriving DecidableEq
inductive Port | zero | one deriving DecidableEq
inductive Layout | normal | reversed deriving DecidableEq
abbrev Reply := Option Key
abbrev Probe := Key → Reply

def other : Key → Key | .a => .d | .d => .a
def swap : Port → Port | .zero => .one | .one => .zero

def pressed : Layout → Port → Key
  | .normal, .zero | .reversed, .one => .a
  | .normal, .one | .reversed, .zero => .d

/-- Der Vergleich gilt für physische Tasten. Die umgekehrte Belegung
vertauscht die beiden Ports und erhält auch Stille. -/
theorem layout (port : Option Port) :
    (port.map swap).map (pressed .reversed) = port.map (pressed .normal) := by
  rcases port with _|(_|_) <;> rfl

inductive Answer | correct | wrong | quiet deriving DecidableEq

def classify (k : Key) : Reply → Answer
  | none => .quiet
  | some x => if x = k then .correct else .wrong

theorem classes (k : Key) (r : Reply) :
    (classify k r = .correct ↔ r = some k) ∧
    (classify k r = .wrong ↔ r = some (other k)) ∧
    (classify k r = .quiet ↔ r = none) := by
  cases k <;> rcases r with _|(_|_) <;> decide

/-- Die Auswertung vergleicht stets dasselbe angezeigte Zeichen k. -/
abbrev displaced (k : Key) (before taught : Probe) :=
  before k = some k ∧ taught k = some (other k)

abbrev revised (k : Key) (before taught later : Probe) :=
  displaced k before taught ∧ later k = some k

abbrev advantage (k : Key) (before taught later control : Probe) :=
  revised k before taught later ∧ control k ≠ some k

theorem no_revision (k : Key) (before taught later : Probe)
    (missing : before k ≠ some k ∨ taught k = none ∨ taught k = some k) :
    ¬ revised k before taught later := by
  rintro ⟨⟨good,bad⟩,_⟩
  rw [good,bad] at missing
  cases k <;> simp [other] at missing

theorem controlled (k : Key) (before taught later control : Probe) :
    advantage k before taught later control ↔
      classify k (before k) = .correct ∧ classify k (taught k) = .wrong ∧
      classify k (later k) = .correct ∧
      (classify k (control k) = .wrong ∨ classify k (control k) = .quiet) := by
  rw [(classes k _).1,(classes k _).2.1,(classes k _).1,
      (classes k _).2.1,(classes k _).2.2]
  have alternatives : control k ≠ some k ↔ control k = some (other k) ∨ control k = none := by
    cases h : control k with
    | none => simp
    | some x => cases k <;> cases x <;> decide
  unfold advantage revised displaced
  rw [alternatives]
  simp only [and_assoc]

/-! Gepaarte Übung. Die Liste enthält die tatsächlich selbst gewählten
Tasten je Fenster. Fehlende Tasten bleiben in der Liste. Für die
Kontrolle muss die Gleichheit dieser Folge einschließlich der Zeiten
und Pausen separat geprüft werden. Der Vergleich benutzt einen festen
Ausgangspunkt nach dem Unterricht, gleiches Testbild, gleiche Uhr
und gleiche sonstige Einflüsse. Eine gemeinsame deterministische
Antwortfunktion ist hier eine Annahme. Der Ausgangspunkt wird nicht
als zusätzlicher Eingang übergeben.
-/
abbrev Experience := Reply × Reply
abbrev Readout := List Experience → Probe

def practice (actions : List Reply) (effect : Key → Reply) : List Experience :=
  actions.map fun a => (a,a.bind effect)

theorem matched (xs : List Reply) (effect : Key → Reply) :
    (practice xs effect).map Prod.fst = xs ∧ (practice xs effect).length = xs.length ∧
    practice [none] effect = [(none,none)] := by
  simp [practice, Function.comp_def]

/-- Auch bei wechselnden Kontrollbildern schließt ein Unterschied
der Antwort eine Erklärung allein über die Handlungsfolge aus.
Die Reihenfolge aller Fenster bleibt Teil des Vergleichs. -/
theorem equal_actions (read : Readout) (k : Key) (actual control : List Experience)
    (same : actual.map Prod.fst = control.map Prod.fst) (diff : read actual k ≠ read control k) :
    actual.map Prod.snd ≠ control.map Prod.snd ∧
    ¬ ∃ f : List Reply → Reply, ∀ history, read history k = f (history.map Prod.fst) := by
  constructor
  · intro images
    apply diff
    have pair (xs : List Experience) : (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    apply congrArg (fun history => read history k)
    calc
      actual = (actual.map Prod.fst).zip (actual.map Prod.snd) := (pair actual).symm
      _ = control := by rw [same,images,pair]
  · rintro ⟨f,only⟩
    exact diff (by rw [only,only,same])

/-- Ändert sich dieselbe Probe bei derselben Handlungsfolge, muss
mindestens ein tatsächlich ausgelöstes Folgebild verschieden sein.
Eine abweichende Regel nur für unbenutzte Tasten reicht nicht. -/
theorem changed_effect (xs : List Reply) (effect : Key → Reply) (read : Readout) (k : Key)
    (diff : read (practice xs some) k ≠ read (practice xs effect) k) :
    ∃ key : Key, some key ∈ xs ∧ effect key ≠ some key := by
  apply Classical.byContradiction
  intro absent
  apply diff
  suffices same : practice xs some = practice xs effect by rw [same]
  apply List.map_congr_left
  intro a mem
  cases a with
  | none => rfl
  | some key =>
    have eq : effect key = some key := Classical.byContradiction fun ne =>
      absent ⟨key,mem,ne⟩
    simp [eq]

/-- Eine Korrektur mit Vorteil gegenüber der Kontrolle schließt bei
diesen Voraussetzungen eine Erklärung allein über die Tastenfolge
aus. Die beiden verglichenen Folgebilder müssen unabhängig belegt sein. -/
theorem paired (k : Key) (before : Probe) (read : Readout) (xs : List Reply)
    (effect : Key → Reply)
    (h : advantage k before (read []) (read (practice xs some)) (read (practice xs effect))) :
    displaced k before (read []) ∧
    (∃ key : Key, some key ∈ xs ∧ effect key ≠ some key) ∧
    ¬ ∃ f : List Reply → Reply, ∀ history, read history k = f (history.map Prod.fst) := by
  have diff : read (practice xs some) k ≠ read (practice xs effect) k := by
    intro same
    exact h.2 (same.symm.trans h.1.2)
  refine ⟨h.1.1,changed_effect xs effect read k diff,?_⟩
  exact (equal_actions read k _ _ ((matched xs some).1.trans (matched xs effect).1.symm) diff).2

/-! Synthetische Gegenbeispiele. Die folgenden Funktionen sind frei
gewählte Antworttabellen. Sie sind keine Messergebnisse.
-/

def inverted : Probe := fun k => some (other k)
def elapsed : Readout := fun history => if history.isEmpty then inverted else some

/-- Beide Zeichen kehren vollständig zurück. Trotz vertauschter Bilder
liefert die Kontrolle dasselbe Ergebnis. Es genügt hier, dass seit der
Unterrichtsprobe überhaupt ein Übungsfenster vergangen ist. -/
theorem full_return_without_effect :
    let xs := [some Key.a,some Key.d]
    let actual := practice xs some
    let swapped := practice xs inverted
    actual ≠ swapped ∧
    ∀ k : Key, revised k some (elapsed []) (elapsed actual) ∧
      ¬ advantage k some (elapsed []) (elapsed actual) (elapsed swapped) := by
  refine ⟨by decide,?_⟩
  intro k
  cases k <;> decide

def hits (r : Probe) := [Key.a,Key.d].countP fun k => r k == some k

/-- Identische Summen können gegenläufige Unterschiede verbergen. -/
theorem equal_totals :
    let actual : Probe := fun _ => some .a
    let control : Probe := fun _ => some .d
    hits actual = hits control ∧ advantage .a some inverted actual control ∧
      advantage .d some inverted control actual := by decide

/-- Stabilität gilt nur an den geprüften Zeitpunkten und erfordert
auch dort für jedes Zeichen eine eigene Prüfung. -/
abbrev stable (k : Key) (before taught : Probe) (checks : List Probe) :=
  checks ≠ [] ∧ ∀ r ∈ checks, revised k before taught r

theorem transient (k : Key) :
    revised k some inverted some ∧ ¬ stable k some inverted [some,inverted] := by
  refine ⟨⟨⟨rfl,rfl⟩,rfl⟩,?_⟩
  intro all
  have later := (all.2 inverted (by simp)).2
  cases k <;> contradiction

end Research.EchoRevision
