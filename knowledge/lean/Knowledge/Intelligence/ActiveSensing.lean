import Mathlib

/-!
# Action-dependent observability and information-seeking behavior

Sources / inspiration: MATHLIB, LEGG, CHOLLET.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Intelligence.ActiveSensing

def ObservationallyEqual (sense : W → A → O) (x y : W) : Prop := ∀ a, sense x a=sense y a
def SeparatingAction (sense : W → A → O) (x y : W) (a : A) : Prop := sense x a ≠ sense y a
def PolicyReadout (sense : W → A → O) (policy : O → Y) (w : W) (a : A) : Y := policy (sense w a)
theorem equal_worlds_equal_response (sense : W → A → O) (policy : O → Y) (x y : W) (h : ObservationallyEqual sense x y) (a : A) : PolicyReadout sense policy x a=PolicyReadout sense policy y a := by unfold PolicyReadout; rw [h a]
theorem separation_refutes_equiv (sense : W → A → O) (x y : W) (a : A) (h : SeparatingAction sense x y a) : ¬ ObservationallyEqual sense x y := by intro he; exact h (he a)
theorem postprocess_cannot_separate (sense : W → A → O) (decode : O → Z) (x y : W) (h : ObservationallyEqual sense x y) : ObservationallyEqual (fun w a => decode (sense w a)) x y := by intro a; rw [h a]
def ActiveDisambiguationTarget (sense : W → A → O) : Prop := ∀ x y, x≠y → ∃ a, SeparatingAction sense x y a

end Knowledge.Intelligence.ActiveSensing
