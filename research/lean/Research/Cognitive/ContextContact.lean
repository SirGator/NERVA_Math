import Std

/-! # Lokale Auswahl eines Kontexts

Ein Kontakt erhält zwei Bits. Nur wenn der Eingang vorliegt, zählt die
Koinzidenz oder ihr Ausbleiben. Die Herkunft der Bits gehört zum Versuch.
Die Sätze setzen weder eine erkennbare Wortgrenze noch eine korrekte
Lehrquelle voraus. Das Auswahlresultat nennt die benötigte Evidenz explizit.
-/

namespace Research.Cognitive.ContextContact

/-- Reihenfolge wie in `nerva::learning::ContextContact`. -/
inductive State where
  | empty | tentative | openGate | protectedGate | disputed
  deriving DecidableEq, Repr

open State

/-- Die Auslese ist auch während eines einzelnen geschützten Konflikts offen. -/
def active : State → Bool
  | .openGate | .protectedGate | .disputed => true
  | _ => false

/-- Lokale Regel. Die Vorgeschichte ändert die Wirkung eines Widerspruchs. -/
def update (s : State) (present coincident : Bool) : State :=
  if !present then s
  else if coincident then
    match s with
    | .empty => .tentative
    | .tentative => .openGate
    | _ => .protectedGate
  else
    match s with
    | .protectedGate => .disputed
    | _ => .empty

theorem absent (s : State) (b : Bool) : update s false b = s := rfl

/-- Folge der tatsächlich am Kontakt beobachteten Koinzidenzbits. -/
def learn (s : State) (xs : List Bool) : State := xs.foldl (fun u b => update u true b) s

theorem learn_append (s : State) (xs ys : List Bool) :
    learn s (xs ++ ys) = learn (learn s xs) ys := List.foldl_append

theorem acquisition :
    learn empty [true] = tentative ∧ learn empty [true, true] = openGate := by decide

theorem active_after_two (s : State) (b : Bool) :
    active (learn s [b, b]) = b := by cases s <;> cases b <;> rfl

theorem three_confirmations (s : State) :
    learn s [true, true, true] = protectedGate := by cases s <;> rfl

/-- Bei gleicher anfänglicher Durchlässigkeit bewirkt derselbe Widerspruch
am offenen und am geschützten Kontakt verschiedene Ausgaben. -/
theorem one_conflict :
    active openGate = active protectedGate ∧
    learn openGate [false] = empty ∧ learn protectedGate [false] = disputed ∧
    active disputed = true ∧ learn disputed [true] = protectedGate := by decide

theorem two_conflicts (s : State) :
    learn s [false, false] = empty := by cases s <;> rfl

/-- Zwischen je zwei Konflikten liegt mindestens eine Bestätigung.
`previous` bezeichnet das letzte am Kontakt beobachtete Bit. -/
def separated : Bool → List Bool → Prop
  | _, [] => True
  | previous, b :: bs => (previous = true ∨ b = true) ∧ separated b bs

/-- Auch beliebig viele isolierte Widersprüche lassen einen geschützten
Kontakt aktiv. Das gilt ebenso für jedes Präfix, das diese Bedingung erfüllt. -/
theorem protected_retention (xs : List Bool) (h : separated true xs) :
    active (learn protectedGate xs) = true := by
  suffices general : ∀ (bs : List Bool) (p : Bool), separated p bs →
      active (learn (if p then protectedGate else disputed) bs) = true from
    general xs true h
  intro bs
  induction bs with
  | nil => intro p _; cases p <;> rfl
  | cons b bs ih =>
    intro p ok
    obtain ⟨step, tail⟩ := ok
    cases p <;> cases b
    · simp at step
    · exact ih true tail
    · exact ih false tail
    · exact ih true tail

variable {Gate : Type}

/-- Dieselbe Folge von Eingängen erreicht alle Kontakte. Jeder erhält
nur die zwei lokalen Bits (Anwesenheit, Koinzidenz). -/
abbrev Frame (Gate : Type) := Gate → Bool × Bool

def train (initial : Gate → State) (frames : List (Frame Gate)) : Gate → State :=
  frames.foldl (fun states frame g => update (states g) (frame g).1 (frame g).2) initial

def evidence (frames : List (Frame Gate)) (g : Gate) : List Bool :=
  frames.filterMap fun f => if (f g).1 then some (f g).2 else none

/-- Entfernt man alle Abwesenheiten je Kontakt, erhält man exakt denselben
Zustand wie bei gemeinsamer Verarbeitung aller Eingänge. -/
theorem train_projection (initial : Gate → State) (frames : List (Frame Gate)) (g : Gate) :
    train initial frames g = learn (initial g) (evidence frames g) := by
  induction frames generalizing initial with
  | nil => rfl
  | cons f fs ih =>
    unfold train
    rw [List.foldl_cons, ← train, ih]
    cases hp : (f g).1 <;> simp [evidence, hp, learn, absent]

theorem untouched (initial : Gate → State) (frames : List (Frame Gate)) (g : Gate)
    (h : evidence frames g = []) : train initial frames g = initial g := by
  rw [train_projection, h]
  rfl

/-- Gleiche lokale Geschichten und gleicher Start verhindern Differenzierung
unabhängig von der Zahl anderer Kontakte. -/
theorem indistinguishable (initial : Gate → State) (frames : List (Frame Gate)) (g k : Gate)
    (start : initial g = initial k) (same : evidence frames g = evidence frames k) :
    train initial frames g = train initial frames k := by
  rw [train_projection, train_projection, start, same]

/-- Ein gemeinsamer Lauf kann beliebig viele Kontakte zugleich erhalten und
andere umstellen. Unberührte Kontakte behalten ihre alte Aktivität. Bei den
übrigen genügen zwei abschließende Beobachtungen in der gewünschten Richtung. -/
theorem retain_and_revise (initial : Gate → State) (frames : List (Frame Gate))
    (wanted : Gate → Bool)
    (h : ∀ g, (evidence frames g = [] ∧ active (initial g) = wanted g) ∨
      ∃ history, evidence frames g = history ++ [wanted g, wanted g]) :
    ∀ g, active (train initial frames g) = wanted g := by
  intro g
  rcases h g with ⟨unused, correct⟩ | ⟨history, eq⟩
  · rw [untouched _ _ g unused, correct]
  · rw [train_projection, eq, learn_append, active_after_two]

/-- Hinreichende Evidenz für eine eindeutige Auswahl im selben Lauf.
Die letzten beiden Beobachtungen am Ziel bestätigen es, an jedem anderen
Kontakt widersprechen sie. Ihre Zeitpunkte dürfen je Kontakt verschieden sein.
Die Wahl des Ziels dient nur der Prüfung und geht nicht in die Regel ein. -/
theorem select_after_two [DecidableEq Gate] (initial : Gate → State)
    (frames : List (Frame Gate)) (target : Gate)
    (h : ∀ g, ∃ history, evidence frames g = history ++ [decide (g = target), decide (g = target)]) :
    ∀ g, active (train initial frames g) = true ↔ g = target := by
  intro g
  rw [retain_and_revise initial frames (fun k => decide (k = target)) (fun k => .inr (h k))]
  exact decide_eq_true_iff

/-- Regression mit zwei Kontakten, jeweils zwei zeitlich versetzten
Beobachtungen und umgekehrter Anfangsbelegung. Das zweite Bit bei fehlendem
Eingang darf den Wechsel in keinem der beiden Kanäle stören. -/
example :
    let a : Frame Bool := fun g => (g, true)
    let b : Frame Bool := fun g => (!g, false)
    let start : Bool → State := fun g => if g then empty else protectedGate
    let finalState := train start [a, b, a, b]
    finalState true = openGate ∧ finalState false = empty := by decide

end Research.Cognitive.ContextContact
