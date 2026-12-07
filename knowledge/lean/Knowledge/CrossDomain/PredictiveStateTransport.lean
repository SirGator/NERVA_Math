import Mathlib
import Knowledge.Foundations.BehavioralQuotients
import Knowledge.Foundations.StateTransport

/-!
# Bridge from state simulation to predictive equivalence

Sources / inspiration: MATHLIB, CAUSALSTATE, NERVA-FRAME.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.PredictiveStateTransport

open Knowledge.Foundations.BehavioralQuotients
open Knowledge.Foundations.StateTransport
variable {S T U Y : Type*}
theorem run_simulation (f : S → U → S) (g : T → U → T) (φ : S → T) (h : Simulation f g φ) (s : S) (us : List U) : φ (run f s us)=run g (φ s) us := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih => simp only [run]; rw [ih,h]
theorem quotient_collision_predictive (f : S → U → S) (g : T → U → T) (φ : S → T) (out : T → Y) (h : Simulation f g φ) {a b : S} (he : φ a=φ b) : Equivalent f (out ∘ φ) a b := by
  intro us; change out (φ (run f a us))=out (φ (run f b us)); rw [run_simulation f g φ h,run_simulation f g φ h,he]
theorem quotient_preserves_all_outputs (f : S → U → S) (g : T → U → T) (φ : S → T) (out : T → Y) (h : Simulation f g φ) (s : S) (us : List U) : (out ∘ φ) (run f s us)=out (run g (φ s) us) := by change out (φ (run f s us))=_; rw [run_simulation f g φ h]
def LearningSafeAbstractionTarget (f : S → U → S) (g : T → U → T) (φ : S → T) (out : S → Y) : Prop := Simulation f g φ ∧ ∃ q : T → Y, ∀ s, q (φ s)=out s

end Knowledge.CrossDomain.PredictiveStateTransport
