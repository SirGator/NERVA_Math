import Mathlib

/-!
# Event order, concurrency and deterministic replay

Sources / inspiration: MATHLIB, NERVA-CORE.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ComputerScience.EventSystems

def execute (f : S → E → S) (s : S) (events : List E) : S := events.foldl f s
def Independent (f : S → E → S) (a b : E) : Prop := ∀ s, f (f s a) b = f (f s b) a
def ReplayEquivalent (f : S → E → S) (a b : List E) : Prop := ∀ s, execute f s a = execute f s b
def CheckpointComplete (encode : S → C) (decode : C → S) : Prop := ∀ s, decode (encode s) = s

theorem append_execution (f : S → E → S) (s : S) (a b : List E) : execute f s (a++b) = execute f (execute f s a) b := by simp [execute, List.foldl_append]
theorem adjacent_swap (f : S → E → S) (a b : E) (h : Independent f a b) (s : S) : execute f s [a,b] = execute f s [b,a] := h s
theorem contextual_swap (f : S → E → S) (a b : E) (h : Independent f a b) (prefix suffix : List E) (s : S) : execute f s (prefix++[a,b]++suffix) = execute f s (prefix++[b,a]++suffix) := by simp only [append_execution]; rw [adjacent_swap f a b h]
theorem complete_checkpoint_replay (f : S → E → S) (e : S → C) (d : C → S) (h : CheckpointComplete e d) (s : S) (events : List E) : execute f (d (e s)) events = execute f s events := by rw [h s]
theorem complete_checkpoint_injective (e : S → C) (d : C → S) (h : CheckpointComplete e d) : Function.Injective e := by intro a b hab; rw [← h a, ← h b, hab]
def BackendEquivalenceTarget (cpu gpu : S → E → S) : Prop := ∀ s events, execute cpu s events = execute gpu s events

end Knowledge.ComputerScience.EventSystems
