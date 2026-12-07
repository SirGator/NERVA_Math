import Mathlib

/-!
# Context-closed string rewriting and compositional reachability

Sources / inspiration: MATHLIB.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.ComputerScience.GrammarDerivation

noncomputable section

inductive Derives (rule : List A → List A → Prop) : List A → List A → Prop
 | refl (w) : Derives rule w w
 | rewrite (l u v r) : rule u v → Derives rule (l++u++r) (l++v++r)
 | trans : Derives rule a b → Derives rule b c → Derives rule a c
theorem context_closed (rule : List A → List A → Prop) (a b l r : List A) (h : Derives rule a b) : Derives rule (l++a++r) (l++b++r) := by
  induction h with
  | refl w => exact Derives.refl _
  | rewrite l₀ u v r₀ hr => simpa [List.append_assoc] using Derives.rewrite (rule := rule) (l++l₀) u v (r₀++r) hr
  | trans h₁ h₂ ih₁ ih₂ => exact Derives.trans ih₁ ih₂
theorem independent_substitution (rule : List A → List A → Prop) (a b c d : List A) (h : Derives rule a b) (k : Derives rule c d) : Derives rule (a++c) (b++d) := by
  apply Derives.trans (b := b++c)
  · simpa using context_closed rule a b [] c h
  · simpa using context_closed rule c d b [] k

end

end Knowledge.ComputerScience.GrammarDerivation
