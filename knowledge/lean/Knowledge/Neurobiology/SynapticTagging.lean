import Mathlib

/-!
# Local tag decay and shared consolidation resource abstraction

Sources / inspiration: MATHLIB, TAGGING, BENNA.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.SynapticTagging

structure Synapse where
  fast : ℝ
  slow : ℝ
  tag : ℝ
def decayTag (ρ : ℝ) (s : Synapse) : Synapse := {s with tag := ρ*s.tag}
def capture (η resource : ℝ) (s : Synapse) : Synapse := {s with slow := s.slow+η*resource*s.tag*(s.fast-s.slow)}
def effective (s : Synapse) : ℝ := s.fast
theorem untagged_no_capture (η r : ℝ) (s : Synapse) (h : s.tag=0) : capture η r s=s := by cases s; simp_all [capture]
theorem no_resource_no_capture (η : ℝ) (s : Synapse) : capture η 0 s=s := by cases s; simp [capture]
theorem capture_gap (η r : ℝ) (s : Synapse) : (capture η r s).fast-(capture η r s).slow=(1-η*r*s.tag)*(s.fast-s.slow) := by simp [capture]; ring
theorem tag_decay_preserves_weights (ρ : ℝ) (s : Synapse) : (decayTag ρ s).fast=s.fast ∧ (decayTag ρ s).slow=s.slow := by exact ⟨rfl,rfl⟩
def TagSelectiveCaptureTarget (η r : ℝ) (s t : Synapse) : Prop := s.tag>0 ∧ t.tag=0 ∧ (capture η r s).slow ≠ s.slow ∧ (capture η r t).slow=t.slow

end Knowledge.Neurobiology.SynapticTagging
