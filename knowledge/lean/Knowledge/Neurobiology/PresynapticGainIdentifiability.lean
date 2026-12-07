import Mathlib

/-!
# Ambiguous release and postsynaptic gain under a fixed mean response

Sources / inspiration: MATHLIB, RELEASE-CODE.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Neurobiology.PresynapticGainIdentifiability

noncomputable section

def meanResponse (p w : ℝ) := p*w
theorem scale_equivalence (p w k : ℝ) (h : k≠0) : meanResponse (p*k) (w/k)=meanResponse p w := by unfold meanResponse; field_simp [h]
theorem response_collision : ∃ a b : ℝ × ℝ, a≠b ∧ meanResponse a.1 a.2=meanResponse b.1 b.2 := by
  refine ⟨(1,1),(1/2,2),?_,?_⟩ <;> norm_num [meanResponse]
theorem known_nonzero_probability_identifies_weight (p a b : ℝ) (hp : p≠0) (h : meanResponse p a=meanResponse p b) : a=b := by
  unfold meanResponse at h; exact mul_left_cancel₀ hp h

end

end Knowledge.Neurobiology.PresynapticGainIdentifiability
