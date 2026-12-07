import Mathlib

/-!
# Locally satisfiable constraints may be globally incompatible

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Emergence.PairwiseFrustration

noncomputable section

def opposed (a b : Bool) : Prop := a≠b
theorem triangle_impossible : ¬ ∃ a b c : Bool, opposed a b ∧ opposed b c ∧ opposed c a := by decide
theorem each_pair_possible : ∃ a b : Bool, opposed a b := by exact ⟨true,false,by decide⟩
def GlobalSatisfiable (constraint : I → I → V → V → Prop) (edges : Set (I × I)) : Prop := ∃ x : I → V, ∀ e∈edges, constraint e.1 e.2 (x e.1) (x e.2)

end

end Knowledge.Emergence.PairwiseFrustration
