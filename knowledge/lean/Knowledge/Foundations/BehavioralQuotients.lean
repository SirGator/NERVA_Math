import Mathlib

/-!
# Predictive equivalence under all finite continuations

Sources / inspiration: MATHLIB, CAUSALSTATE, NERVA-FRAME.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Foundations.BehavioralQuotients

variable {S U Y : Type*}
def run (f : S → U → S) : S → List U → S
  | s, [] => s
  | s, u :: us => run f (f s u) us
def Equivalent (f : S → U → S) (out : S → Y) (a b : S) : Prop :=
  ∀ us, out (run f a us) = out (run f b us)
theorem equivalent_refl (f : S → U → S) (out : S → Y) (a : S) : Equivalent f out a a := by intro us; rfl
theorem equivalent_symm (f : S → U → S) (out : S → Y) {a b : S} (h : Equivalent f out a b) : Equivalent f out b a := by intro us; exact (h us).symm
theorem equivalent_trans (f : S → U → S) (out : S → Y) {a b c : S} (h₁ : Equivalent f out a b) (h₂ : Equivalent f out b c) : Equivalent f out a c := by intro us; exact (h₁ us).trans (h₂ us)
theorem step_respects_equivalence (f : S → U → S) (out : S → Y) {a b : S} (h : Equivalent f out a b) (u : U) : Equivalent f out (f a u) (f b u) := by intro us; exact h (u :: us)
theorem equivalent_same_readout (f : S → U → S) (out : S → Y) {a b : S} (h : Equivalent f out a b) : out a = out b := h []
def MinimalPredictiveStateTarget (f : S → U → S) (out : S → Y) : Prop := ∀ a b, Equivalent f out a b → a = b

end Knowledge.Foundations.BehavioralQuotients
