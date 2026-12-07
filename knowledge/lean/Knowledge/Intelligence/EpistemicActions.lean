import Mathlib

/-!
# Cost-sensitive information gathering with explicit utility assumptions

Sources / inspiration: MATHLIB, CHOLLET, LEGG.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Intelligence.EpistemicActions

def netGain (before after cost : ℝ) : ℝ := before-after-cost
theorem worthwhile_iff (before after cost : ℝ) : 0<netGain before after cost ↔ after+cost<before := by unfold netGain; constructor <;> intro h <;> linarith
theorem zero_information_costly (before cost : ℝ) (hc : 0<cost) : netGain before before cost<0 := by unfold netGain; linarith
theorem two_stage_telescopes (before mid after c₁ c₂ : ℝ) : netGain before mid c₁+netGain mid after c₂=netGain before after (c₁+c₂) := by unfold netGain; ring
def EndogenousExplorationTarget (uncertainty : S → ℝ) (act : S → A → S) (policy : S → A) (cost : A → ℝ) : Prop := ∀ s, (∃ a, 0<netGain (uncertainty s) (uncertainty (act s a)) (cost a)) → 0<netGain (uncertainty s) (uncertainty (act s (policy s))) (cost (policy s))

end Knowledge.Intelligence.EpistemicActions
