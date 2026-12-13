import Std

/-! # Gemeinsame Stütze für einen lokalen Kontext

Für denselben Versatz und Nachbarreiz wird ein Zähler über verschiedene
Abfragesignale hinweg geteilt. Ein Treffer bedeutet, dass das Zentrum
zusammen mit dem vorgeführten Zeichen aktiv war. Die Zählung sieht keine
Aufgabenlösung und kein Merkmal der semantischen Relevanz.
-/

namespace Research.Cognitive.ContextSupport

/-- Zwei Schritte Gewinn bis 31, ein Schritt Verlust bis null. -/
def step (s : Nat) (hit : Bool) : Nat := if hit then min 31 (s + 2) else s - 1

def score (s : Nat) (xs : List Bool) : Nat := xs.foldl step s

/-- `active` ist die Auslese des zugehörigen Kontakts aus `ContextContact`. -/
def gate (active : Bool) (threshold s : Nat) : Bool := active && decide (threshold ≤ s)

/-- Ein Bit pro Paar legt die erste Beobachtung fest. Die zweite ist jeweils
entgegengesetzt. Zwischen verschiedenen Paaren gibt es keine Ordnungsannahme. -/
def balanced (order : List Bool) : List Bool := order.flatMap fun b => [b, !b]

theorem balanced_length (order : List Bool) :
    (balanced order).length = 2 * order.length := by
  induction order with
  | nil => rfl
  | cons b bs ih =>
    change (_ :: _ :: balanced bs).length = _
    simp only [List.length_cons]
    omega

theorem pair_gain (s : Nat) (b : Bool) :
    min 30 (s + 1) ≤ step (step s b) (!b) := by
  cases b <;> simp [step] <;> omega

theorem balanced_lower_bound (order : List Bool) (s : Nat) :
    min 30 (s + order.length) ≤ score s (balanced order) := by
  induction order generalizing s with
  | nil => exact Nat.min_le_right 30 s
  | cons b bs ih =>
    have gain := pair_gain s b
    change _ ≤ score (step (step s b) (!b)) (balanced bs)
    apply Nat.le_trans _ (ih _)
    rw [List.length_cons]
    omega

theorem from_zero (order : List Bool) :
    min order.length 30 ≤ score 0 (balanced order) := by
  simpa [Nat.min_comm] using balanced_lower_bound order 0

/-- Selbst eine beliebige Fortsetzung kostet höchstens einen Punkt
je lokaler Beobachtung. Die Anfangsschranke ist bei Sättigung nötig. -/
theorem arbitrary_tail (s : Nat) (bound : s ≤ 31) (xs : List Bool) :
    s - xs.length ≤ score s xs := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl s
  | cons b bs ih =>
    have inc : step s b ≤ 31 ∧ s - 1 ≤ step s b := by
      cases b <;> simp [step] <;> omega
    apply Nat.le_trans _ (ih (step s b) inc.1)
    rw [List.length_cons]
    omega

theorem bounded (s : Nat) (bound : s ≤ 31) (xs : List Bool) :
    score s xs ≤ 31 := by
  induction xs generalizing s with
  | nil => exact bound
  | cons b bs ih =>
    apply ih (step s b)
    cases b <;> simp [step] <;> omega

theorem after_twenty_four (order tail : List Bool) (pairs : order.length = 24)
    (short : tail.length ≤ 6) : 18 ≤ score 0 (balanced order ++ tail) := by
  have base := from_zero order
  unfold score
  rw [List.foldl_append]
  apply Nat.le_trans _ (arbitrary_tail _ (bounded 0 (by decide) (balanced order)) tail)
  omega

/-- In diesem Bereich haben die Schwellen 4, 8 und 16 dieselbe Wirkung.
Die Auslese hängt weiterhin vom kontaktlokalen Zustand ab. -/
theorem thresholds (order tail : List Bool) (pairs : order.length = 24)
    (short : tail.length ≤ 6) (active : Bool) (t : Nat) (small : t ≤ 18) :
    gate active t (score 0 (balanced order ++ tail)) = active := by
  have h := Nat.le_trans small (after_twenty_four order tail pairs short)
  simp [gate, h]

/-- Gleiche Gesamthäufigkeiten genügen nicht. Wenn alle Treffer vor
allen Fehltreffern liegen, geht durch Sättigung ein Teil des Gewinns verloren. -/
theorem grouped_counterexample :
    score 0 (List.replicate 24 true ++ List.replicate 24 false) = 7 ∧
    score 0 (List.replicate 24 false ++ List.replicate 24 true) = 31 := by decide

/-- Eine zufällig stets mitgezeigte Nachbarschaft kann ebenso viele
Treffer liefern. Selbst an der höchsten Schwelle lässt der Zähler einen
solchen aktiven Konkurrenten durch. Die Herkunft der Treffer bleibt offen. -/
theorem spurious_support :
    score 0 (List.replicate 16 true) = 31 ∧
    gate true 31 (score 0 (List.replicate 16 true)) = true := by decide

end Research.Cognitive.ContextSupport
