import Mathlib

/-!
# Rate counts fail to identify temporal responses

Sources / inspiration: MATHLIB, POLYCHRONY, TIME-CELLS.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Counterexamples.TemporalAndRateAliasing

def count (xs : List Bool) : ℕ := (xs.filter id).length
def early (xs : List Bool) : Bool := xs.headD false
theorem same_count_different_first : count [true,false] = count [false,true] ∧ early [true,false] ≠ early [false,true] := by decide
theorem rate_not_sufficient : ¬ ∃ f : ℕ → Bool, ∀ xs, f (count xs) = early xs := by
  rintro ⟨f,h⟩; have ha := h [true,false]; have hb := h [false,true]; simp [count,early] at ha hb; rw [ha] at hb; contradiction
def rateInvariant (read : List Bool → Y) : Prop := ∀ a b, count a = count b → read a = read b

end Knowledge.Counterexamples.TemporalAndRateAliasing
