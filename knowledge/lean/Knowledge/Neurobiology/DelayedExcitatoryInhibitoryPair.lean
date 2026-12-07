import Mathlib

/-!
# Two-tap excitatory/inhibitory temporal filter

Sources / inspiration: MATHLIB, DISINHIBITION, FADING.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Neurobiology.DelayedExcitatoryInhibitoryPair

noncomputable section

def response (a b now prev : ℝ) := a*now-b*prev
theorem constant_response (a b x : ℝ) : response a b x x=(a-b)*x := by unfold response; ring
theorem balanced_suppresses_constant (a x : ℝ) : response a a x x=0 := by simp [response]
theorem balanced_detects_change (a x y : ℝ) : response a a x y=a*(x-y) := by unfold response; ring
theorem onset_offset_opposite (a x : ℝ) : response a a x 0= -response a a 0 x := by unfold response; ring

end

end Knowledge.Neurobiology.DelayedExcitatoryInhibitoryPair
