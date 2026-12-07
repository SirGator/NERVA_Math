import Mathlib

/-!
# Finite communication rounds and graph dependence

Sources / inspiration: MATHLIB, EFFECTOME.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.ComputerScience.CommunicationRounds

def Within (edge : I → I → Prop) : ℕ → I → I → Prop
  | 0, i, j => i = j
  | n+1, i, j => Within edge n i j ∨ ∃ k, Within edge n i k ∧ edge k j
theorem within_refl (e : I → I → Prop) (n : ℕ) (i : I) : Within e n i i := by induction n with | zero => rfl | succ n ih => exact Or.inl ih
theorem within_monotone_step (e : I → I → Prop) (n : ℕ) (i j : I) (h : Within e n i j) : Within e (n+1) i j := Or.inl h
theorem extend_path (e : I → I → Prop) (n : ℕ) (i j k : I) (h : Within e n i j) (he : e j k) : Within e (n+1) i k := Or.inr ⟨j,h,he⟩
def RoundLocalTarget (edge : I → I → Prop) (run : ℕ → (I → V) → I → V) : Prop := ∀ n x y j, (∀ i, Within edge n i j → x i = y i) → run n x j = run n y j

end Knowledge.ComputerScience.CommunicationRounds
