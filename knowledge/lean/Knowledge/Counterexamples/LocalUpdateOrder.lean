import Mathlib

/-!
# Shared-state reads can invalidate parallel updates despite different write coordinates

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Counterexamples.LocalUpdateOrder

noncomputable section

def copyRight (s : ℕ × ℕ) : ℕ × ℕ := (s.2,s.2)
def copyLeft (s : ℕ × ℕ) : ℕ × ℕ := (s.1,s.1)
theorem order_matters : copyRight (copyLeft (0,1)) ≠ copyLeft (copyRight (0,1)) := by decide

end

end Knowledge.Counterexamples.LocalUpdateOrder
