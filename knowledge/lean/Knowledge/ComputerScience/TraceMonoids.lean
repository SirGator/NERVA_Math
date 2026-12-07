import Mathlib

/-!
# Independent event updates and schedule commutation

Sources / inspiration: MATHLIB, NERVA-CORE.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ComputerScience.TraceMonoids

variable {S E : Type*}
def applyEvents (f : S → E → S) : S → List E → S
  | s, [] => s
  | s, e::es => applyEvents f (f s e) es
def Independent (f : S → E → S) (a b : E) : Prop := ∀ s, f (f s a) b = f (f s b) a
theorem independent_symm (f : S → E → S) {a b : E} (h : Independent f a b) : Independent f b a := by intro s; exact (h s).symm
theorem adjacent_swap (f : S → E → S) {a b : E} (h : Independent f a b) (s : S) (rest : List E) : applyEvents f s (a::b::rest) = applyEvents f s (b::a::rest) := by simp only [applyEvents]; rw [h]
theorem apply_append (f : S → E → S) (s : S) (xs ys : List E) : applyEvents f s (xs++ys) = applyEvents f (applyEvents f s xs) ys := by induction xs generalizing s with | nil => rfl | cons e es ih => exact ih (f s e)
theorem swap_inside (f : S → E → S) {a b : E} (h : Independent f a b) (s : S) (pre post : List E) : applyEvents f s (pre++a::b::post) = applyEvents f s (pre++b::a::post) := by rw [apply_append,apply_append]; exact adjacent_swap f h _ _
def OrderIndependentRuntimeTarget (f : S → E → S) : Prop := ∀ a b, Independent f a b

end Knowledge.ComputerScience.TraceMonoids
