module

public import Mathlib

@[expose] public section

/-! LR-0073. Signed event streams. An address may include position and colour. -/
namespace Research.Perception.InformationPreservation

variable {Address : Type*}

def events (x : ℕ → Address → ℤ) (t : ℕ) (i : Address) := x (t+1) i - x t i

theorem recover (x : ℕ → Address → ℤ) (n : ℕ) (i : Address) :
    x 0 i + ∑ t ∈ Finset.range n, events x t i = x n i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    unfold events
    ring

/-- An adapted camera that drops the initial frame has a precise ambiguity. -/
theorem equal_events_iff (x y : ℕ → Address → ℤ) :
    events x = events y ↔ ∀ t i, x t i - y t i = x 0 i - y 0 i := by
  constructor
  · intro h t i
    have a := recover x t i
    rw [h] at a
    linarith [recover y t i]
  · intro h
    funext t i
    unfold events
    linarith [h t i, h (t+1) i]

theorem stream_injective {x y : ℕ → Address → ℤ}
    (initial : x 0 = y 0) (same : events x = events y) : x = y := by
  funext t i
  have h := (equal_events_iff x y).mp same t i
  rw [initial] at h
  omega

def gray (a b c : ℕ) := (a + b + c) / 3

theorem colour_collision :
    gray 255 0 0 = gray 0 255 0 ∧ gray 0 0 1 = gray 0 0 0 ∧
      ((255, 0, 0) : ℕ × ℕ × ℕ) ≠ (0, 255, 0) := by decide

end Research.Perception.InformationPreservation
