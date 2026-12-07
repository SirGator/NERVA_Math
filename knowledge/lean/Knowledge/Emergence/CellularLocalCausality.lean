import Mathlib

/-!
# One-step finite neighborhood and composed causal dependence

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Emergence.CellularLocalCausality

noncomputable section

def Local (N : I → Set I) (f : (I → A) → I → A) : Prop := ∀ x y i,(∀ j ∈ N i,x j=y j) → f x i=f y i
def twoHop (N M : I → Set I) (i : I) : Set I := {k | ∃ j ∈ M i,k ∈ N j}
theorem local_composition (N M : I → Set I) (f g : (I → A) → I → A) (hf : Local N f) (hg : Local M g) : Local (twoHop N M) (g ∘ f) := by
  intro x y i h; apply hg; intro j hj; apply hf; intro k hk; exact h k ⟨j,hj,hk⟩
theorem two_hop_contains (N M : I → Set I) (i j k : I) (hj : j ∈ M i) (hk : k ∈ N j) : k ∈ twoHop N M i := by exact ⟨j,hj,hk⟩

end

end Knowledge.Emergence.CellularLocalCausality
