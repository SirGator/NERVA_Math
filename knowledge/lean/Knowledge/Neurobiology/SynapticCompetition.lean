import Mathlib

/-!
# Fixed-resource competition and normalization tradeoffs

Sources / inspiration: MATHLIB, NERVA-CORE, ZENKE.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.SynapticCompetition

def budget (a b : ℝ) : ℝ := a+b
def transfer (a b δ : ℝ) : ℝ × ℝ := (a+δ,b-δ)
noncomputable def normalizedA (a b total : ℝ) : ℝ := total*a/(a+b)
noncomputable def normalizedB (a b total : ℝ) : ℝ := total*b/(a+b)
theorem transfer_conserves (a b δ : ℝ) : budget (transfer a b δ).1 (transfer a b δ).2=budget a b := by simp [budget,transfer] <;> ring
theorem transfer_cost (a b δ : ℝ) (h : 0<δ) : (transfer a b δ).2<b := by simp [transfer]; linarith
theorem normalization_budget (a b T : ℝ) (h : a+b ≠ 0) : normalizedA a b T+normalizedB a b T=T := by unfold normalizedA normalizedB; field_simp [h] <;> ring
theorem zero_not_revived (b T : ℝ) : normalizedA 0 b T=0 := by simp [normalizedA]
theorem fixed_budget_no_joint_gain (a b c d : ℝ) (h : a+b=c+d) (ha : a<c) : d<b := by linarith
def ResourcePreservingAcquisitionTarget (before after : I → ℝ) («protected» : Set I) (newIndex : I) : Prop := (∀ i ∈ «protected», before i≤after i) ∧ before newIndex<after newIndex

end Knowledge.Neurobiology.SynapticCompetition
