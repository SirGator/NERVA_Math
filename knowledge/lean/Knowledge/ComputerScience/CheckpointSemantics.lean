import Mathlib

/-!
# Exact replay, hidden state and fork isolation

Sources / inspiration: MATHLIB, NERVA-CORE, NERVA-DEFERRED.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ComputerScience.CheckpointSemantics

def Replay (step : S → U → S) : S → List U → S
  | s, [] => s
  | s,u::us => Replay step (step s u) us
def CompleteCheckpoint (save : S → C) (load : C → S) : Prop := ∀ s, load (save s)=s
def ReplayEquivalent (step : S → U → S) (r : S → Y) (a b : S) : Prop := ∀ us, r (Replay step a us)=r (Replay step b us)
def Fork (s : S) : S × S := (s,s)
def updateLeft (f : S → S) (p : S × S) : S × S := (f p.1,p.2)
theorem restore_exact (save : S → C) (load : C → S) (h : CompleteCheckpoint save load) (step : S → U → S) (s : S) (us : List U) : Replay step (load (save s)) us = Replay step s us := by rw [h]
theorem fork_right_unchanged (f : S → S) (s : S) : (updateLeft f (Fork s)).2=s := rfl
theorem incomplete_checkpoint_collision (save : S → C) (load : C → S) (a b : S) (h : save a=save b) (hn : a ≠ b) : ¬ CompleteCheckpoint save load := by intro hc; exact hn (by rw [← hc a,← hc b,h])
theorem replay_step_equiv (step : S → U → S) (r : S → Y) (a b : S) (h : ReplayEquivalent step r a b) (u : U) : ReplayEquivalent step r (step a u) (step b u) := by intro us; exact h (u::us)
def ObservationalCheckpointTarget (save : S → C) (load : C → S) (step : S → U → S) (r : S → Y) : Prop := ∀ s, ReplayEquivalent step r (load (save s)) s

end Knowledge.ComputerScience.CheckpointSemantics
