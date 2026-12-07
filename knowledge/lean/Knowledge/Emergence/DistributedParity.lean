import Mathlib

/-!
# Collective information absent from either component alone

Sources / inspiration: MATHLIB, INFOMORPHIC.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Emergence.DistributedParity

noncomputable section

def parity (x : Bool × Bool) : Bool := x.1 != x.2
theorem no_first_decoder : ¬ ∃ d : Bool → Bool, ∀ x : Bool × Bool, d x.1=parity x := by
  rintro ⟨d,h⟩; have h₀ := h (false,false); have h₁ := h (false,true); simp [parity] at h₀ h₁; rw [h₀] at h₁; contradiction
theorem no_second_decoder : ¬ ∃ d : Bool → Bool, ∀ x : Bool × Bool, d x.2=parity x := by
  rintro ⟨d,h⟩; have h₀ := h (false,false); have h₁ := h (true,false); simp [parity] at h₀ h₁; rw [h₀] at h₁; contradiction
theorem joint_decoder : ∃ d : Bool × Bool → Bool, ∀ x, d x=parity x := ⟨parity,by intro x; rfl⟩

end

end Knowledge.Emergence.DistributedParity
