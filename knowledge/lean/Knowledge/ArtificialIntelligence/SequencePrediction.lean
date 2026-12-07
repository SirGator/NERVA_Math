import Mathlib

/-!
# History ambiguity and irreducible point prediction error

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ArtificialIntelligence.SequencePrediction

def Error (pred : H → ℝ) (h : H) (y : ℝ) : ℝ := |pred h-y|
def UniformPrediction (pred : H → ℝ) (possible : H → ℝ → Prop) (ε : ℝ) : Prop := ∀ h y, possible h y → Error pred h y ≤ ε
noncomputable def Midpoint (a b : ℝ) : ℝ := (a+b)/2
theorem midpoint_equal_error (a b : ℝ) : |Midpoint a b-a|=|Midpoint a b-b| := by rw [show Midpoint a b-a= -(Midpoint a b-b) by unfold Midpoint; ring,abs_neg]
theorem ambiguous_lower_bound (p a b : ℝ) : |a-b| ≤ |p-a|+|p-b| := by calc |a-b| = |(a-p)+(p-b)| := by congr 1; ring
  _ ≤ _ := by simpa [abs_sub_comm a p] using abs_add_le (a-p) (p-b)
theorem impossibility_uniform (pred : H → ℝ) (possible : H → ℝ → Prop) (h : H) (a b ε : ℝ) (ha : possible h a) (hb : possible h b) (hgap : 2*ε < |a-b|) : ¬ UniformPrediction pred possible ε := by intro hu; have h1 := hu h a ha; have h2 := hu h b hb; have h3 := ambiguous_lower_bound (pred h) a b; unfold Error at h1 h2; linarith
def UncertaintyRepresentationTarget (pred : H → Set ℝ) (possible : H → ℝ → Prop) : Prop := ∀ h y, possible h y → y ∈ pred h

end Knowledge.ArtificialIntelligence.SequencePrediction
