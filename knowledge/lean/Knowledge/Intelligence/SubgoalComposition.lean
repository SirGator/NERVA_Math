import Mathlib

/-!
# Composable skills and transfer under invariant interfaces

Sources / inspiration: MATHLIB, CHOLLET.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Intelligence.SubgoalComposition

variable {S : Type*}
def Achieves (f : S → S) (P Q : S → Prop) : Prop := ∀ s, P s → Q (f s)
theorem compose_skills (f g : S → S) (P Q R : S → Prop) (hf : Achieves f P Q) (hg : Achieves g Q R) : Achieves (g ∘ f) P R := by intro s hs; exact hg _ (hf _ hs)
theorem strengthen_precondition (f : S → S) (P P' Q : S → Prop) (h : Achieves f P Q) (hp : ∀ s, P' s→P s) : Achieves f P' Q := by intro s hs; exact h s (hp s hs)
theorem weaken_postcondition (f : S → S) (P Q Q' : S → Prop) (h : Achieves f P Q) (hq : ∀ s, Q s→Q' s) : Achieves f P Q' := by intro s hs; exact hq _ (h s hs)
theorem preserved_subgoal (f g : S → S) (P Q : S → Prop) (hf : Achieves f P Q) (hg : Achieves g Q Q) : Achieves (g ∘ f) P Q := compose_skills f g P Q Q hf hg
def EmergentSkillCompositionTarget (learn : List (S → S) → S → S) (f g : S → S) (P Q : S → Prop) : Prop := Achieves (learn [f,g]) P Q

end Knowledge.Intelligence.SubgoalComposition
