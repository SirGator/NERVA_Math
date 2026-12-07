import Mathlib
import Knowledge.Foundations.Locality
import Knowledge.Neurobiology.DendriticBranchIsolation

/-!
# Necessary and sufficient local observations in a branch coupling toy

Sources / inspiration: MATHLIB, NERVA-COUPLING, DENDRITES.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.BranchInformationBridge

open Knowledge.Foundations.Locality
open Knowledge.Neurobiology.DendriticBranchIsolation
def observe (s : ℝ × ℝ) : ℝ := s.1
def desired (η pre c : ℝ) (s : ℝ × ℝ) : ℝ := branchUpdate η pre s.1 s.2 c
theorem independent_branch_sufficient (η pre : ℝ) : FactorsThrough observe (desired η pre 0) := ⟨fun x => η*pre*x,by intro s; simp [observe,desired,branchUpdate]⟩
theorem hidden_branch_insufficient (η pre c : ℝ) (h : η*pre*c≠0) : ¬ FactorsThrough observe (desired η pre c) := by
  apply impossible_local_target observe (desired η pre c) (0,1) (0,0) rfl
  apply active_coupling_detectable; simpa using h
theorem branch_pair_sufficient (η pre c : ℝ) : FactorsThrough (fun s : ℝ × ℝ => s) (desired η pre c) := ⟨desired η pre c,by intro s; rfl⟩
def EndogenousBranchIsolationTarget (control : ℝ → ℝ) (η pre : ℝ) : Prop := ∀ c, FactorsThrough observe (desired η pre (control c))

end Knowledge.CrossDomain.BranchInformationBridge
