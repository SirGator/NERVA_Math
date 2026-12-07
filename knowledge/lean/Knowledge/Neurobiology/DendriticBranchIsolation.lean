import Mathlib

/-!
# Branch-specific updates and cross-branch coupling

Sources / inspiration: MATHLIB, DENDRITES, NERVA-COUPLING.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.DendriticBranchIsolation

def branchUpdate (η pre branch other coupling : ℝ) : ℝ := η*pre*(branch+coupling*other)
theorem cross_branch_difference (η pre branch a b c : ℝ) : branchUpdate η pre branch a c-branchUpdate η pre branch b c=η*pre*c*(a-b) := by unfold branchUpdate; ring
theorem zero_coupling_independent (η pre branch a b : ℝ) : branchUpdate η pre branch a 0=branchUpdate η pre branch b 0 := by simp [branchUpdate]
theorem active_coupling_detectable (η pre branch a b c : ℝ) (h : η*pre*c*(a-b) ≠ 0) : branchUpdate η pre branch a c ≠ branchUpdate η pre branch b c := by intro he; apply h; rw [← cross_branch_difference,he,sub_self]
theorem inactive_pre_blocks_coupling (η branch a b c : ℝ) : branchUpdate η 0 branch a c=branchUpdate η 0 branch b c := by simp [branchUpdate]
def ContextSelectiveBranchTarget (f : ℝ → ℝ → ℝ) : Prop := ∃ a b c, f a c ≠ f b c

end Knowledge.Neurobiology.DendriticBranchIsolation
