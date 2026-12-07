import Mathlib

/-!
# Temporal basis coding and phase aliasing

Sources / inspiration: MATHLIB, TIME-CELLS.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Neurobiology.TimeCellSequences

def response (center time width : ℝ) : Prop := |time-center| ≤ width
def bank (centers : I → ℝ) (width time : ℝ) : I → Prop := fun i => response (centers i) time width
theorem center_active (c w : ℝ) (h : 0 ≤ w) : response c c w := by simpa [response] using h
theorem disjoint_fields (a b w t : ℝ) (h : 2*w < |a-b|) : ¬ (response a t w ∧ response b t w) := by
  rintro ⟨ha,hb⟩; unfold response at ha hb
  have htri : |a-b| ≤ |t-a|+|t-b| := calc
    |a-b| = |(a-t)+(t-b)| := by congr 1; ring
    _ ≤ |a-t|+|t-b| := abs_add_le _ _
    _ = |t-a|+|t-b| := by rw [abs_sub_comm a t]
  linarith
def TimingDiscriminable (centers : I → ℝ) (width a b : ℝ) : Prop := ∃ i, response (centers i) a width ∧ ¬ response (centers i) b width
theorem identical_time_not_discriminable (c : I → ℝ) (w t : ℝ) : ¬ TimingDiscriminable c w t t := by rintro ⟨i,h,hn⟩; exact hn h
def EmergentTimeBasisTarget (encode : ℕ → S) : Prop := Function.Injective encode

end Knowledge.Neurobiology.TimeCellSequences
