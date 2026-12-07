import Mathlib

/-!
# Event traces, causal prefixes and future blindness

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.ComputerScience.EventCausality

def prefix (xs : List A) (n : ℕ) : List A := xs.take n
def Causal (f : List A → ℕ → B) : Prop := ∀ xs ys n, prefix xs n = prefix ys n → f xs n = f ys n
def prefixRead (g : List A → B) (xs : List A) (n : ℕ) : B := g (prefix xs n)
theorem prefix_reader_causal (g : List A → B) : Causal (prefixRead g) := by intro xs ys n h; simp [prefixRead,h]
theorem causal_no_future (f : List A → ℕ → B) (h : Causal f) (xs ys : List A) (n : ℕ) (he : prefix xs n = prefix ys n) : f xs n = f ys n := h xs ys n he
theorem constant_reader_causal (b : B) : Causal (fun (_ : List A) (_ : ℕ) => b) := by intro xs ys n h; rfl
def StreamingEquivalenceTarget (f : List A → ℕ → B) (step : S → A → S) (s : S) (out : S → B) : Prop := ∀ xs n, f xs n = out ((prefix xs n).foldl step s)

end Knowledge.ComputerScience.EventCausality
