import Mathlib

/-!
# Finite machine behavioral distinction by input words

Sources / inspiration: MATHLIB, ANGLUIN.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ComputerScience.DistinguishingWords

noncomputable section

def run (step : S → A → S) (s : S) : List A → S
  | [] => s
  | a::w => run step (step s a) w
def Equivalent (step : S → A → S) (out : S → O) (s t : S) : Prop := ∀ w, out (run step s w)=out (run step t w)
theorem run_append (f : S → A → S) (s : S) (u v : List A) : run f s (u++v)=run f (run f s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simpa [run] using ih (f s a)
theorem equivalent_step (f : S → A → S) (out : S → O) (s t : S) (h : Equivalent f out s t) (a : A) : Equivalent f out (f s a) (f t a) := by
  intro w; exact h (a::w)
theorem equivalent_initial_output (f : S → A → S) (out : S → O) (s t : S) (h : Equivalent f out s t) : out s=out t := h []

end

end Knowledge.ComputerScience.DistinguishingWords
