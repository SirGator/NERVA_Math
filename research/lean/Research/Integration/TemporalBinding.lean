import Research.Cognitive.ContextContact
import Research.Cognitive.ContextSupport

/-! # Zeitlich bestätigte Belegung und Bindung an beide Ränder

Die Messung liefert je Ort eine Folge von Belegungsbits. Der Leser
sieht nur die daraus geschätzte Maske und die unmittelbaren Nachbarn.
Wir trennen die geometrische Bedingung, die lokale Bestätigung und das
Lernen der beiden Abfragen an demselben Speicher. -/

namespace Research.Integration.TemporalBinding

open Research.Cognitive.ContextContact

abbrev Mask := Nat → Bool

inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

/-- Vor dem Streifen ist der Nachbar unbelegt. Ein endlicher Streifen
wird nach rechts durch unbelegte Orte fortgesetzt. -/
def neighbor (m : Mask) : Side → Nat → Bool
  | .left, 0 => false
  | .left, i + 1 => m i
  | .right, i => m (i + 1)

def Edge (m : Mask) (d : Side) (i : Nat) : Prop :=
  m i = true ∧ ¬ neighbor m d i = true

/-- Jede Abfrage soll genau einen Ort melden. -/
def Joint (m : Mask) (lo hi : Nat) : Prop :=
  (∀ i, Edge m .left i ↔ i = lo) ∧ (∀ i, Edge m .right i ↔ i = hi)

def Interval (m : Mask) (lo hi : Nat) : Prop :=
  ∀ i, m i = true ↔ lo ≤ i ∧ i ≤ hi

/-- Beide eindeutigen Antworten verlangen genau das vollständige Intervall.
Jede Lücke und jede zusätzliche Insel verletzen die gemeinsame Bedingung.
Auch ein einzelnes Zentrum und der Streifenanfang sind zugelassen. -/
theorem joint_iff_interval (m : Mask) {lo hi : Nat} (ordered : lo ≤ hi) :
    Joint m lo hi ↔ Interval m lo hi := by
  constructor
  · rintro ⟨left, right⟩ i
    induction i with
    | zero =>
      have h := left 0
      simp [Edge, neighbor] at h
      rw [h]
      omega
    | succ i ih =>
      have h₁ := left (i + 1)
      have h₂ := right i
      cases a : m i <;> cases b : m (i + 1) <;>
        simp [Edge, neighbor, a, b] at h₁ h₂ ih ⊢ <;> omega
  · intro h
    unfold Interval at h
    constructor
    · intro i
      cases i <;> simp [Edge, neighbor, h] <;> omega
    · intro i
      simp only [Edge, neighbor, h]
      omega

/-- Die lokalen Vorgeschichten dürfen verschieden lang sein. -/
def infer (initial : Nat → State) (history : Nat → List Bool) : Mask :=
  fun i => active (learn (initial i) (history i))

def LastTwo (history : Nat → List Bool) (truth : Mask) : Prop :=
  ∀ i, ∃ past, history i = past ++ [truth i, truth i]

/-- Eine hinreichende Bedingung an die Beobachtungen. Die Verlässlichkeit
der Sensoren selbst wird hier vorausgesetzt. -/
theorem infer_after_two (initial : Nat → State) {history : Nat → List Bool}
    {truth : Mask} (ok : LastTwo history truth) : infer initial history = truth := by
  funext i
  obtain ⟨past, eq⟩ := ok i
  unfold infer
  rw [eq, learn_append, active_after_two]

/-- Die acht Kontakte werden an allen Orten gemeinsam verwendet.
Der Schlüssel besteht aus Abfrage, Richtung und Belegung des Nachbarn. -/
abbrev Bank := Bool → Side → Bool → State

def Emits (b : Bank) (c : Bool) (m : Mask) (i : Nat) (d : Side) : Prop :=
  m i = true ∧ active (b c d (neighbor m d i)) = true

/-- Pro Abfrage ist genau ein Signal mit eindeutigem Ort und eindeutiger
Richtung erlaubt. Zwei Signale am selben Ort zählen getrennt. -/
def ReadBoth (b : Bank) (first : Bool) (m : Mask) (lo hi : Nat) : Prop :=
  (∀ i d, Emits b first m i d ↔ i = lo ∧ d = .left) ∧
  (∀ i d, Emits b (!first) m i d ↔ i = hi ∧ d = .right)

universe u
variable {α : Type u} [DecidableEq α]

/-- Für ein belegtes Zentrum liefert die Übereinstimmung mit dem
vorgeführten Zeichen lokale Evidenz. Es gibt keine Zieladresse. -/
def teach (b : Bank) (cue : Bool) (m : Mask) (samples : List (Nat × α))
    (teacher : α) : Bank := fun c d n =>
  if c = cue then
    samples.foldl (fun s p =>
      update s (m p.1 && decide (neighbor m d p.1 = n)) (decide (p.2 = teacher))) (b c d n)
  else b c d n

/-- Ein Durchgang zeigt dieselbe exakte Maske mit drei Symbolen von
links nach rechts für beide Abfragen. Der Lehrer darf deren Bedeutung
vertauschen. -/
def lesson (b : Bank) (first : Bool) (x y z : α) : Bank :=
  let m : Mask := fun i => decide (i < 3)
  let samples := [(0, x), (1, y), (2, z)]
  teach (teach b first m samples x) (!first) m samples z

def course (first : Bool) (x y z : α) : Bank :=
  let step := fun b => lesson b first x y z
  step (step (step (fun _ _ _ => .empty)))

private def evidence : Side → Bool → Bool → List Bool
  | .left, false, f => [f]
  | .right, false, f => [!f]
  | .left, true, f => [false, !f]
  | .right, true, f => [f, false]

private theorem skipped (s : State) (bit : Bool) : update s false bit = s := rfl

private theorem lesson_effect {x y z : α} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (b : Bank) (first c : Bool) (d : Side) (n : Bool) :
    lesson b first x y z c d n =
      learn (b c d n) (evidence d n (decide (c = first))) := by
  cases first <;> cases c <;> cases d <;> cases n <;>
    simp [lesson, teach, neighbor, skipped, Ne.symm xy, yz, zx, Ne.symm zx, evidence, learn]

/-- Nur der unbelegte Nachbar auf der erlernten Seite gibt den Kanal
frei. Die inneren Kontakte erhalten höchstens abwechselnde Bestätigung.
Der Satz gilt für beide Zuordnungen der Abfragesignale. -/
theorem calibrated {x y z : α} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (first c : Bool) (d : Side) (n : Bool) :
    active (course first x y z c d n) =
      (decide (d = if c = first then Side.left else Side.right) && !n) := by
  unfold course
  simp only [lesson_effect xy yz zx]
  cases first <;> cases c <;> cases d <;> cases n <;> rfl

/-- Nach der Kalibrierung entspricht die gemeinsame Abfrage genau
der Intervallbedingung. Die Kontakte sind beim Auslesen eingefroren. -/
theorem learned_joint_iff {x y z : α} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (first : Bool) (m : Mask) {lo hi : Nat} (ordered : lo ≤ hi) :
    ReadBoth (course first x y z) first m lo hi ↔ Interval m lo hi := by
  rw [← joint_iff_interval m ordered]
  have left (i : Nat) (d : Side) :
      Emits (course first x y z) first m i d ↔ Edge m .left i ∧ d = .left := by
    cases d <;> simp [Emits, calibrated xy yz zx, Edge]
  have right (i : Nat) (d : Side) :
      Emits (course first x y z) (!first) m i d ↔ Edge m .right i ∧ d = .right := by
    cases d <;> simp [Emits, calibrated xy yz zx, Edge]
  constructor
  · intro h
    exact ⟨fun i => by simpa [left] using h.1 i .left,
           fun i => by simpa [right] using h.2 i .right⟩
  · intro h
    exact ⟨fun i d => by rw [left, h.1], fun i d => by rw [right, h.2]⟩

/-- Zwei zuletzt zutreffende Beobachtungen je Ort genügen nach der
Kalibrierung für beliebige Lage und Länge eines zusammenhängenden Wortes.
Beide Abfragen verwenden denselben Speicher und dieselbe Maske. -/
theorem transfer_after_two {x y z : α} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (first : Bool) (initial : Nat → State) {history : Nat → List Bool} {truth : Mask}
    {lo hi : Nat} (ordered : lo ≤ hi) (shape : Interval truth lo hi)
    (ok : LastTwo history truth) :
    ReadBoth (course first x y z) first (infer initial history) lo hi := by
  rw [infer_after_two initial ok, learned_joint_iff xy yz zx first truth ordered]
  exact shape

open Research.Cognitive.ContextSupport (score step)

/-- Alternative Schätzung. Ein Treffer steht hier für die Übereinstimmung
zweier Messwerte desselben Ortes. Jeder Zähler beginnt bei null. -/
def supportMask (history : Nat → List Bool) : Mask :=
  fun i => decide (8 ≤ score 0 (history i))

/-- Höchstens zwei Punkte Gewinn je Treffer, höchstens ein Punkt
Verlust je Fehltreffer. Die untere Schranke berücksichtigt die Sättigung. -/
theorem score_bounds (s : Nat) (xs : List Bool) :
    score s xs ≤ s + 2 * xs.count true ∧
    min 31 (s + 2 * xs.count true) + xs.count true ≤ score s xs + xs.length := by
  induction xs generalizing s with
  | nil => simpa [score] using Nat.min_le_right 31 s
  | cons bit xs ih =>
    have h := ih (step s bit)
    rw [show score s (bit :: xs) = score (step s bit) xs from rfl]
    cases bit <;> simp [step] at h ⊢ <;> omega

/-- Sechs Treffer aus acht Vergleichen im Wort und höchstens drei
Treffer außerhalb genügen für die gemeinsame Auslese. Außerhalb darf
die Zahl der Vergleiche etwa durch Abschneiden am Bildrand abweichen. -/
theorem transfer_by_support {x y z : α} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (first : Bool) (history : Nat → List Bool) {lo hi : Nat} (ordered : lo ≤ hi)
    (inside : ∀ i, lo ≤ i → i ≤ hi →
      (history i).length = 8 ∧ 6 ≤ (history i).count true)
    (outside : ∀ i, i < lo ∨ hi < i → (history i).count true ≤ 3) :
    ReadBoth (course first x y z) first (supportMask history) lo hi := by
  rw [learned_joint_iff xy yz zx first _ ordered]
  intro i
  simp only [supportMask, decide_eq_true_eq]
  have bounds := score_bounds 0 (history i)
  by_cases h : lo ≤ i ∧ i ≤ hi
  · have hits := inside i h.1 h.2
    omega
  · have hits := outside i (by omega)
    omega

/-- Bei vier oder fünf Treffern unter acht Beobachtungen kann allein
die Reihenfolge darüber entscheiden, ob die Schwelle erreicht wird. -/
theorem order_matters (n : Nat) (h : n = 4 ∨ n = 5) :
    score 0 (List.replicate n true ++ List.replicate (8 - n) false) < 8 ∧
    8 ≤ score 0 (List.replicate (8 - n) false ++ List.replicate n true) := by
  rcases h with rfl | rfl <;> decide

end Research.Integration.TemporalBinding
