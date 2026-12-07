import Mathlib

/-!
# Reset semantics and separation of durable state

Sources / inspiration: MATHLIB, NERVA-HORIZON.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.ComputerScience.PersistentState

structure State (V M : Type*) where
  volatile : V
  durable : M
def reset (v : V) (s : State V M) : State V M := ⟨v,s.durable⟩
def fullReset (v : V) (m : M) (_ : State V M) : State V M := ⟨v,m⟩
theorem reset_preserves_memory (v : V) (s : State V M) : (reset v s).durable = s.durable := rfl
theorem reset_idempotent (v : V) (s : State V M) : reset v (reset v s) = reset v s := by cases s; rfl
theorem reset_distinct_memory (v : V) (x y : State V M) (h : x.durable ≠ y.durable) : reset v x ≠ reset v y := by intro he; exact h (congrArg State.durable he)
theorem full_reset_collision (v : V) (m : M) (x y : State V M) : fullReset v m x = fullReset v m y := rfl
def NativeResetRecallTarget (v : V) (read : State V M → O) (x y : State V M) : Prop := read (reset v x) ≠ read (reset v y)

end Knowledge.ComputerScience.PersistentState
