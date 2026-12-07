import Mathlib
import Knowledge.Foundations.Systems
import Knowledge.Mathematics.Information
import Knowledge.ArtificialIntelligence.Generalization

/-!
# Memory capacity, representation and native recall

Sources / inspiration: NERVA-FRAME, CHOLLET, SHANNON.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.CrossDomain.MemoryAndInformation

open Knowledge.Foundations.Systems
open Knowledge.Mathematics.Information
open Knowledge.ArtificialIntelligence.Generalization

def HistoryMemory (sys : System S U Y) (memory : S → M) (historyTarget : List U → M) : Prop := ∀ xs, memory (run sys xs) = historyTarget xs

theorem history_collision_rules_out_memory (sys : System S U Y) (m : S → M) (target : List U → M) (xs ys : List U)
    (h : run sys xs = run sys ys) (hd : target xs ≠ target ys) : ¬ HistoryMemory sys m target := by
  intro hm; apply hd; rw [← hm xs, ← hm ys,h]

theorem finite_memory_history_bound [Fintype H] [Fintype S] (encode : H → S) (recall : S → H)
    (h : Lossless encode recall) : Fintype.card H ≤ Fintype.card S := finite_capacity encode recall h

def ContextualMemory (repr : X → Z) (context : C → Z → Y) (target : C → X → Y) : Prop := ∀ c x, context c (repr x) = target c x

theorem contextual_representation_collision (r : X → Z) (read : C → Z → Y) (target : C → X → Y)
    (h : ContextualMemory r read target) (a b : X) (he : r a = r b) : ∀ c, target c a = target c b := by
  intro c; rw [← h c a,← h c b,he]

def NativeRecall (state : S) (cue : X) (nativeOutput : S → X → Y) (target : Y) : Prop := nativeOutput state cue = target

def Decodability (state : S) (repr : S → X → Z) (target : X → Y) : Prop := ∃ decoder : Z → Y, ∀ x, decoder (repr state x) = target x

def DecoderFreeRecallTarget (state : S) (nativeOutput : S → X → Y) (target : X → Y) : Prop := ∀ x, NativeRecall state x nativeOutput (target x)

end Knowledge.CrossDomain.MemoryAndInformation
