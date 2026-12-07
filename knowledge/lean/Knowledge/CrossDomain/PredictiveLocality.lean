import Knowledge.ArtificialIntelligence.PredictiveStates

/-!
# Local observations and predictive sufficient statistics

Sources / inspiration: MATHLIB, CAUSALSTATE, NERVA-COUPLING.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.CrossDomain.PredictiveLocality

open Knowledge.ArtificialIntelligence.PredictiveStates
variable {H F L Z : Type*}
def LocalPredictor (obs : H → L) (p : H → F → ℝ) : Prop := ∃ rule : L → F → ℝ, ∀ h f, rule (obs h) f = p h f
theorem local_prediction_sufficient (obs : H → L) (p : H → F → ℝ) (h : LocalPredictor obs p) : Sufficient p obs := by
  obtain ⟨r,hr⟩ := h; intro a b hab f; rw [← hr a f,← hr b f,hab]
theorem local_prediction_impossible (obs : H → L) (p : H → F → ℝ) (a b : H) (f : F) (ho : obs a = obs b) (hp : p a f ≠ p b f) : ¬ LocalPredictor obs p := fun h => hp (local_prediction_sufficient obs p h a b ho f)
theorem added_trace_must_separate (obs : H → L) (trace : H → Z) (p : H → F → ℝ) (a b : H) (f : F) (ho : obs a = obs b) (hp : p a f ≠ p b f) (h : LocalPredictor (fun x => (obs x,trace x)) p) : trace a ≠ trace b := by
  intro ht; exact local_prediction_impossible (fun x => (obs x,trace x)) p a b f (Prod.ext ho ht) hp h
def LocalPredictiveTraceTarget (obs : H → L) (trace : H → Z) (p : H → F → ℝ) : Prop := LocalPredictor (fun h => (obs h,trace h)) p

end Knowledge.CrossDomain.PredictiveLocality
