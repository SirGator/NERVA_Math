import Mathlib

/-!
# Relational invariants and paired trajectories

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Foundations.InvariantRelations

def PairedClosed (f : S → U → S) (R : S → S → Prop) : Prop := ∀ x y u, R x y → R (f x u) (f y u)
def evolve (f : S → U → S) (x : S) (us : List U) : S := us.foldl f x
theorem paired_evolution (f : S → U → S) (R : S → S → Prop) (h : PairedClosed f R) (x y : S) (hxy : R x y) (us : List U) : R (evolve f x us) (evolve f y us) := by
  induction us generalizing x y with
  | nil => exact hxy
  | cons u us ih => exact ih (f x u) (f y u) (h x y u hxy)
theorem equality_closed (f : S → U → S) : PairedClosed f Eq := by intro x y u h; subst y; rfl
theorem intersect_closed (f : S → U → S) (P Q : S → S → Prop) (hp : PairedClosed f P) (hq : PairedClosed f Q) : PairedClosed f (fun x y => P x y ∧ Q x y) := by
  intro x y u h; exact ⟨hp x y u h.1,hq x y u h.2⟩
def OutputRespects (R : S → S → Prop) (out : S → O) : Prop := ∀ x y, R x y → out x = out y
theorem invariant_readout (f : S → U → S) (R : S → S → Prop) (out : S → O) (hc : PairedClosed f R) (ho : OutputRespects R out) (x y : S) (hxy : R x y) (us : List U) : out (evolve f x us) = out (evolve f y us) := ho _ _ (paired_evolution f R hc x y hxy us)

end Knowledge.Foundations.InvariantRelations
