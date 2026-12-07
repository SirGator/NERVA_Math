import Mathlib

/-!
# Invariance, task transfer and abstraction sufficiency

Sources / inspiration: MATHLIB, CHOLLET.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Intelligence.TransferAndAbstraction

def Sufficient (rep : X → Z) (target : X → Y) : Prop := ∃ read : Z → Y, ∀ x, read (rep x)=target x
def Invariant (rep : X → Z) (transform : X → X) : Prop := ∀ x, rep (transform x)=rep x
def Refines (r : X → Z) (s : X → W) : Prop := ∃ f : Z → W, ∀ x, f (r x)=s x
theorem transfer_refinement (r : X → Z) (s : X → W) (t : X → Y) (h : Refines r s) (k : Sufficient s t) : Sufficient r t := by obtain ⟨f,hf⟩:=h; obtain ⟨g,hg⟩:=k; exact ⟨g ∘ f,fun x => by simp [hf,hg]⟩
theorem invariance_transfers (rep : X → Z) (t : X → Y) (g : X → X) (h : Invariant rep g) (k : Sufficient rep t) : Invariant t g := by obtain ⟨r,hr⟩:=k; intro x; rw [← hr (g x),← hr x,h x]
theorem wrong_invariance_blocks_transfer (r : X → Z) (t : X → Y) (g : X → X) (h : Invariant r g) (x : X) (hn : t (g x)≠t x) : ¬ Sufficient r t := by intro hs; exact hn (invariance_transfers r t g h hs x)
def MultiTaskRepresentationTarget (r : X → Z) (tasks : Set (X → Y)) : Prop := ∀ t ∈ tasks, Sufficient r t

end Knowledge.Intelligence.TransferAndAbstraction
