import Mathlib

/-!
# Macroscopic measurements, invariance and hidden microstate differences

Sources / inspiration: MATHLIB, CAUSALMACRO, AVALANCHES.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Emergence.OrderParameters

def MacroClosed (micro : S → S) (coarse : S → M) («macro» : M → M) : Prop := ∀ s, coarse (micro s)=«macro» (coarse s)
def MacroCollision (coarse : S → M) (a b : S) : Prop := coarse a=coarse b
def EffectiveInteraction (coarse : S → M) (f g : S → S) : Prop := ∃ s, coarse (f s)≠coarse (g s)
theorem macro_collision_preserved (micro : S → S) (c : S → M) (m : M → M) (h : MacroClosed micro c m) (a b : S) (he : MacroCollision c a b) : MacroCollision c (micro a) (micro b) := by unfold MacroCollision at *; rw [h,h,he]
theorem hidden_micro_refutes_closure (micro : S → S) (c : S → M) (a b : S) (he : c a=c b) (hn : c (micro a)≠c (micro b)) : ¬ ∃ m, MacroClosed micro c m := by rintro ⟨m,h⟩; exact hn (macro_collision_preserved micro c m h a b he)
theorem macro_effect_requires_micro_effect (c : S → M) (f g : S → S) (h : EffectiveInteraction c f g) : ∃ s, f s≠g s := by obtain ⟨s,h⟩:=h; exact ⟨s,fun he=>h (congrArg c he)⟩
def AutonomousMacroDynamicsTarget (micro : S → S) (c : S → M) : Prop := ∃ m, MacroClosed micro c m

end Knowledge.Emergence.OrderParameters
