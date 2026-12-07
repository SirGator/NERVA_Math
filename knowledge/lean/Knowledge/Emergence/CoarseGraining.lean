import Mathlib

/-!
# Macrostate closure, degeneracy and causal abstraction

Sources / inspiration: CAUSALMACRO, DEGENERACY, MATHLIB.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Emergence.CoarseGraining

def ClosedMacro (micro : S → S) («macro» : M → M) (q : S → M) : Prop := ∀ x, q (micro x) = «macro» (q x)
def DegenerateCode (q : S → M) : Prop := ∃ a b, a ≠ b ∧ q a = q b
def MacroPredictable (micro : S → S) (q : S → M) : Prop := ∀ a b, q a = q b → q (micro a) = q (micro b)
def MacroSensitive (q : S → M) (a b : S) : Prop := q a ≠ q b

theorem closure_predictable (f : S → S) (g : M → M) (q : S → M) (h : ClosedMacro f g q) : MacroPredictable f q := by intro a b he; rw [h a,h b,he]
theorem macro_aliasing_no_closure (f : S → S) (q : S → M) (a b : S) (he : q a = q b) (hd : q (f a) ≠ q (f b)) : ¬ ∃ g, ClosedMacro f g q := by rintro ⟨g,hg⟩; exact hd (closure_predictable f g q hg a b he)
theorem degenerate_not_injective (q : S → M) (h : DegenerateCode q) : ¬ Function.Injective q := by rintro hi; obtain ⟨a,b,hn,he⟩ := h; exact hn (hi he)
theorem macro_compose (f : S → S) (g : M → M) (h : N → N) (a : S → M) (b : M → N) (ha : ClosedMacro f g a) (hb : ClosedMacro g h b) : ClosedMacro f h (b ∘ a) := by intro x; simp [Function.comp_def,ha x,hb (a x)]
def CausalEmergenceTarget (microScore macroScore : ℝ) (δ : ℝ) : Prop := microScore+δ ≤ macroScore

end Knowledge.Emergence.CoarseGraining
