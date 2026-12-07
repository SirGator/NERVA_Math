import Mathlib

/-!
# Deterministic compression and future indistinguishability

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ComputerScience.FiniteStateCollision

noncomputable section

def update (f : S → A → S) (s : S) (xs : List A) : S := xs.foldl f s
theorem identical_future (f : S → A → S) (s t : S) (h : s=t) (xs : List A) : update f s xs=update f t xs := by rw [h]
theorem history_collision_persists (f : S → A → S) (s : S) (x y z : List A) (h : update f s x=update f s y) : update f s (x++z)=update f s (y++z) := by simp only [update,List.foldl_append] at *; rw [h]
theorem lossless_requires_injective (encode : H → S) (decode : S → H) (h : ∀ x, decode (encode x)=x) : Function.Injective encode := by intro x y he; rw [← h x,← h y,he]

end

end Knowledge.ComputerScience.FiniteStateCollision
