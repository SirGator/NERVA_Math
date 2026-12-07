import Mathlib

/-!
# Degenerate conductance configurations and robustness

Sources / inspiration: MATHLIB, COMPENSATION.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.CompensatingConductances

def drive (g₁ g₂ r₁ r₂ : ℝ) : ℝ := g₁*r₁+g₂*r₂
def compensated (g₁ g₂ r₁ r₂ k : ℝ) : ℝ × ℝ := (g₁+k*r₂,g₂-k*r₁)
theorem compensation_preserves_drive (g₁ g₂ r₁ r₂ k : ℝ) : drive (compensated g₁ g₂ r₁ r₂ k).1 (compensated g₁ g₂ r₁ r₂ k).2 r₁ r₂ = drive g₁ g₂ r₁ r₂ := by unfold compensated drive; ring
theorem compensation_distinct (g₁ g₂ r₁ r₂ k : ℝ) (h : k*r₂ ≠ 0) : (compensated g₁ g₂ r₁ r₂ k).1 ≠ g₁ := by unfold compensated; intro he; apply h; linarith
theorem changed_context_exposes (g₁ g₂ r₁ r₂ k s₁ s₂ : ℝ) : drive (compensated g₁ g₂ r₁ r₂ k).1 (compensated g₁ g₂ r₁ r₂ k).2 s₁ s₂-drive g₁ g₂ s₁ s₂ = k*(r₂*s₁-r₁*s₂) := by unfold drive compensated; ring
def PhysicalCompensationTarget (g₁ g₂ r₁ r₂ k : ℝ) : Prop := 0 ≤ (compensated g₁ g₂ r₁ r₂ k).1 ∧ 0 ≤ (compensated g₁ g₂ r₁ r₂ k).2

end Knowledge.Neurobiology.CompensatingConductances
