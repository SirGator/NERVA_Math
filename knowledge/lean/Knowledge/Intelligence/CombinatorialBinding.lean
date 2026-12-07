import Mathlib

/-!
# Role-filler binding and order-sensitive reconstruction

Sources / inspiration: MATHLIB, CHOLLET, MIXED-SELECTIVITY.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Intelligence.CombinatorialBinding

noncomputable section

def bind (a b : A) : A × A := (a,b)
def forgetOrder (p : ℝ × ℝ) := p.1+p.2
theorem binding_injective (a b c d : A) (h : bind a b=bind c d) : a=c ∧ b=d := by exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
theorem sum_loses_roles (a b : ℝ) : forgetOrder (bind a b)=forgetOrder (bind b a) := by simp [forgetOrder,bind,add_comm]
theorem role_collision (a b : ℝ) (h : a≠b) : bind a b≠bind b a := by intro he; exact h (binding_injective a b b a he).1

end

end Knowledge.Intelligence.CombinatorialBinding
