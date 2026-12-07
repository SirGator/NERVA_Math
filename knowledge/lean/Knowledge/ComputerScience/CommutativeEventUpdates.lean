import Mathlib

/-!
# Reordering independent event handlers

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.ComputerScience.CommutativeEventUpdates

noncomputable section

def run (step : S → E → S) (s : S) (events : List E) := events.foldl step s
def Independent (step : S → E → S) (a b : E) : Prop := ∀ s, step (step s a) b = step (step s b) a
theorem swap_prefix (step : S → E → S) (a b : E) (s : S) (xs : List E) (h : Independent step a b) : run step s (a::b::xs) = run step s (b::a::xs) := by
  simp [run,List.foldl_cons,h s]
theorem swap_middle (step : S → E → S) (a b : E) (s : S) (pre post : List E) (h : Independent step a b) : run step s (pre++a::b::post) = run step s (pre++b::a::post) := by
  simp only [run,List.foldl_append]; exact swap_prefix step a b _ post h

end

end Knowledge.ComputerScience.CommutativeEventUpdates
