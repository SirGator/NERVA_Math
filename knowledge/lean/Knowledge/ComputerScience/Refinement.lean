import Mathlib

/-!
# Simulation relations and implementation abstraction

Sources / inspiration: MATHLIB, NERVA-CORE.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ComputerScience.Refinement

def Refines (f : C → U → C) (g : A → U → A) (α : C → A) : Prop := ∀ c u, α (f c u) = g (α c) u
def run (f : S → U → S) : S → List U → S
  | s, [] => s
  | s,u::us => run f (f s u) us
def Invariant (f : S → U → S) (p : S → Prop) : Prop := ∀ s u, p s → p (f s u)
theorem refinement_run (f : C → U → C) (g : A → U → A) (α : C → A) (h : Refines f g α) (c : C) (us : List U) : α (run f c us) = run g (α c) us := by induction us generalizing c with | nil => rfl | cons u us ih => simp only [run]; rw [ih,h]
theorem refinement_composes (f : C → U → C) (g : A → U → A) (k : B → U → B) (α : C → A) (β : A → B) (h : Refines f g α) (i : Refines g k β) : Refines f k (β ∘ α) := by intro c u; simp only [Function.comp_apply]; rw [h,i]
theorem invariant_pullback (f : C → U → C) (g : A → U → A) (α : C → A) (p : A → Prop) (h : Refines f g α) (hp : Invariant g p) : Invariant f (p ∘ α) := by intro c u hc; change p (α (f c u)); rw [h]; exact hp _ _ hc
def NativeOutputAgreement (r : C → Y) (s : A → Y) (α : C → A) : Prop := ∀ c, r c = s (α c)
theorem output_refinement (f : C → U → C) (g : A → U → A) (α : C → A) (r : C → Y) (s : A → Y) (h : Refines f g α) (hr : NativeOutputAgreement r s α) (c : C) (us : List U) : r (run f c us) = s (run g (α c) us) := by rw [hr,refinement_run f g α h]
def NumericalRefinementTarget (r : C → ℝ) (s : A → ℝ) (α : C → A) (ε : ℝ) : Prop := ∀ c, |r c-s (α c)| ≤ ε

end Knowledge.ComputerScience.Refinement
