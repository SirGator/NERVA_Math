import Mathlib

/-!
# Delay-chain memory without feedback

Sources / inspiration: MATHLIB, FEEDMEM, MEMTRACE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.FeedforwardMemory

def step (input : α) (s : α × α × α) : α × α × α := (input,s.1,s.2.1)
theorem current_input (u : α) (s : α × α × α) : (step u s).1 = u := rfl
theorem one_step_delay (u v : α) (s : α × α × α) : (step v (step u s)).2.1 = u := rfl
theorem two_step_delay (u v w : α) (s : α × α × α) : (step w (step v (step u s))).2.2 = u := rfl
theorem initial_state_erased (u v w : α) (s t : α × α × α) : step w (step v (step u s)) = step w (step v (step u t)) := rfl
def ThreeStepMemoryTarget (f : α → S → S) (read : S → α) : Prop := ∀ u v w s, read (f w (f v (f u s))) = u

end Knowledge.Neurobiology.FeedforwardMemory
