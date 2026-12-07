import Mathlib

/-!
# Multiplicative local context and compartment gating

Sources / inspiration: MATHLIB, DENDRITES, INFOMORPHIC.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.DendriticGating

def gate (x c : ℝ) : ℝ := x*c
def compartment (localDrive context bias : ℝ) : ℝ := gate localDrive context+bias
def twoBranch (a b ga gb : ℝ) : ℝ := gate a ga+gate b gb
def localUpdate (η pre branchPost : ℝ) : ℝ := η*pre*branchPost
theorem closed_gate (x : ℝ) : gate x 0=0 := by simp [gate]
theorem no_input_no_modulated_signal (c : ℝ) : gate 0 c=0 := by simp [gate]
theorem branch_isolation (a b c ga : ℝ) : twoBranch a b ga 0=twoBranch a c ga 0 := by simp [twoBranch,gate]
theorem context_difference (x a b : ℝ) : gate x a-gate x b=x*(a-b) := by unfold gate; ring
theorem local_gate_blocks_update (η pre context : ℝ) : localUpdate η pre (gate 0 context)=0 := by simp [localUpdate,gate]
def ContextualCreditTarget (drive : S → ℝ) (ctx : S → ℝ) (desired : S → ℝ) : Prop := ∀ s, gate (drive s) (ctx s)=desired s

end Knowledge.Neurobiology.DendriticGating
