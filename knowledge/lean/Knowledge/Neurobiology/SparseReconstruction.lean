import Mathlib

/-!
# Two identical dictionary atoms and nonunique sparse representations

Sources / inspiration: MATHLIB, SPARSE-CODING.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.SparseReconstruction

noncomputable section

def reconstruct (d a b : ℝ) := d*a+d*b
def penalty (a b : ℝ) := |a|+|b|
theorem coefficient_transfer (d a b t : ℝ) : reconstruct d (a+t) (b-t)=reconstruct d a b := by unfold reconstruct; ring
theorem equal_penalty_nonnegative (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : penalty a b=penalty (a+b) 0 := by simp [penalty,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg (add_nonneg ha hb)]
theorem identical_atoms_ambiguous (d : ℝ) : reconstruct d 1 0=reconstruct d 0 1 ∧ penalty 1 0=penalty 0 1 := by constructor <;> simp [reconstruct,penalty]

end

end Knowledge.Neurobiology.SparseReconstruction
