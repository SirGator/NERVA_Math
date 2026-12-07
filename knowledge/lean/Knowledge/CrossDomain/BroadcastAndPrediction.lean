import Mathlib
import Knowledge.Consciousness.GlobalBroadcastCapacity
import Knowledge.ArtificialIntelligence.PredictionAmbiguity

/-!
# Capacity bound for a globally accessible predictive state

Sources / inspiration: MATHLIB, GNWT, SHANNON, CAUSALSTATE.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.BroadcastAndPrediction

open Knowledge.Consciousness.GlobalBroadcastCapacity
open Knowledge.ArtificialIntelligence.PredictionAmbiguity
variable {H R F : Type*}
theorem exact_future_broadcast_capacity [Fintype F] [Fintype R] (encode : F → R) (h : PredictivelySufficient encode (id : F → F)) : Fintype.card F≤Fintype.card R := by apply broadcast_cardinality encode; obtain ⟨d,hd⟩ := h; exact ⟨d,hd⟩
theorem insufficient_future_states [Fintype F] [Fintype R] (encode : F → R) (h : Fintype.card R<Fintype.card F) : ¬ PredictivelySufficient encode (id : F → F) := by intro hp; exact (not_le_of_gt h) (exact_future_broadcast_capacity encode hp)
def SelectivePredictionAccessTarget (encode : H → R) (future : H → F) : Prop := PredictivelySufficient encode future

end Knowledge.CrossDomain.BroadcastAndPrediction
