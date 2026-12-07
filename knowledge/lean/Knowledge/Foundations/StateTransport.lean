import Mathlib

/-!
# Semiconjugacy and transport of invariant properties

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Foundations.StateTransport

variable {S T U : Type*}
def Simulation (f : S → U → S) (g : T → U → T) (φ : S → T) : Prop := ∀ s u, φ (f s u) = g (φ s) u
theorem simulation_comp {V : Type*} (f : S → U → S) (g : T → U → T) (h : V → U → V) (φ : S → T) (ψ : T → V) (a : Simulation f g φ) (b : Simulation g h ψ) : Simulation f h (ψ ∘ φ) := by intro s u; change ψ (φ (f s u)) = h (ψ (φ s)) u; rw [a,b]
theorem fiber_preserved (f : S → U → S) (g : T → U → T) (φ : S → T) (h : Simulation f g φ) {a b : S} (hab : φ a = φ b) (u : U) : φ (f a u) = φ (f b u) := by rw [h,h,hab]
theorem transport_invariant (f : S → U → S) (g : T → U → T) (φ : S → T) (h : Simulation f g φ) (P : T → Prop) (hi : ∀ t u, P t → P (g t u)) (s : S) (u : U) (hp : P (φ s)) : P (φ (f s u)) := by rw [h]; exact hi _ _ hp
def FaithfulRefinementTarget (φ : S → T) : Prop := Function.Injective φ

end Knowledge.Foundations.StateTransport
