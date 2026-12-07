import Mathlib

/-!
# Invariant preservation under arbitrary finite input histories

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Foundations.ReachableInvariants

noncomputable section

def evolve (f : S → U → S) (s : S) : List U → S
  | [] => s
  | u :: us => evolve f (f s u) us
def Closed (f : S → U → S) (P : S → Prop) : Prop := ∀ s u, P s → P (f s u)
theorem preserves (f : S → U → S) (P : S → Prop) (h : Closed f P) (s : S) (hs : P s) (us : List U) : P (evolve f s us) := by
  induction us generalizing s with
  | nil => exact hs
  | cons u us ih => exact ih (f s u) (h s u hs)
theorem closed_intersection (f : S → U → S) (P Q : S → Prop) (hp : Closed f P) (hq : Closed f Q) : Closed f (fun s => P s ∧ Q s) := by
  intro s u h; exact ⟨hp s u h.1, hq s u h.2⟩
theorem no_escape (f : S → U → S) (P : S → Prop) (h : Closed f P) (s t : S) (hs : P s) (ht : ¬ P t) (us : List U) : evolve f s us ≠ t := by
  intro he; exact ht (he ▸ preserves f P h s hs us)

end

end Knowledge.Foundations.ReachableInvariants
