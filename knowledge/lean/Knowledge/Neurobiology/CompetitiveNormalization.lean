import Mathlib

/-!
# Common resource normalization and coupled synaptic changes

Sources / inspiration: MATHLIB, NERVA-COUPLING, NERVA-CORE.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.CompetitiveNormalization

noncomputable def normalize (B x y : ℝ) : ℝ × ℝ := (B*x/(x+y),B*y/(x+y))
theorem total_budget (B x y : ℝ) (h : x+y≠0) : (normalize B x y).1+(normalize B x y).2=B := by unfold normalize; field_simp [h] <;> ring
theorem cross_product_ratio (B x y : ℝ) : (normalize B x y).1*y=(normalize B x y).2*x := by unfold normalize; ring
theorem zero_stays_zero (B y : ℝ) : (normalize B 0 y).1=0 := by simp [normalize]
theorem competitor_effect (B x y z : ℝ) (h₁ : x+y≠0) (h₂ : x+z≠0) : (normalize B x y).1-(normalize B x z).1=B*x*(z-y)/((x+y)*(x+z)) := by unfold normalize; field_simp [h₁,h₂]; ring
def IndependentBudgetTarget (B : ℝ) : Prop := ∀ x y z : ℝ, (normalize B x y).1=(normalize B x z).1

end Knowledge.Neurobiology.CompetitiveNormalization
