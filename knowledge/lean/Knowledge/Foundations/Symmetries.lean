import Mathlib

/-!
# Equivariance, invariant initial states and symmetry breaking

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Foundations.Symmetries

def Equivariant (f : S → S) (g : S → S) : Prop := ∀ s, f (g s) = g (f s)
def FixedBy (g : S → S) (s : S) : Prop := g s = s
def InvariantReadout (r : S → Y) (g : S → S) : Prop := ∀ s, r (g s) = r s
def iterate (f : S → S) (s : S) : ℕ → S
  | 0 => s
  | n+1 => f (iterate f s n)
theorem fixed_preserved (f g : S → S) (h : Equivariant f g) (s : S) (hs : FixedBy g s) : FixedBy g (f s) := by unfold FixedBy at *; rw [← h s, hs]
theorem fixed_orbit (f g : S → S) (h : Equivariant f g) (s : S) (hs : FixedBy g s) (n : ℕ) : FixedBy g (iterate f s n) := by induction n with | zero => exact hs | succ n ih => exact fixed_preserved f g h _ ih
theorem equivariant_comp (f h g : S → S) (hf : Equivariant f g) (hh : Equivariant h g) : Equivariant (f ∘ h) g := by intro s; simp only [Function.comp_apply]; rw [hh, hf]
theorem invariant_identifies_orbit (r : S → Y) (g : S → S) (h : InvariantReadout r g) (s : S) : r s = r (g s) := (h s).symm
def SpontaneousSymmetryBreakingTarget (f g : S → S) (s : S) : Prop := FixedBy g s ∧ ∃ n, ¬ FixedBy g (iterate f s n)
theorem no_deterministic_break (f g : S → S) (h : Equivariant f g) (s : S) : ¬ SpontaneousSymmetryBreakingTarget f g s := by rintro ⟨hs,n,hn⟩; exact hn (fixed_orbit f g h s hs n)

end Knowledge.Foundations.Symmetries
