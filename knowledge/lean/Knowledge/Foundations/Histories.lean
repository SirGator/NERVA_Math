import Mathlib

/-!
# Causal histories, observational equivalence and extensions

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Foundations.Histories

def evolve (f : S → U → S) : S → List U → S
  | s, [] => s
  | s, u::us => evolve f (f s u) us
def historyReadout (f : S → U → S) (r : S → Y) (s : S) (h : List U) : Y := r (evolve f s h)
def FutureEquivalent (f : S → U → S) (r : S → Y) (s t : S) : Prop := ∀ h, historyReadout f r s h = historyReadout f r t h
def HistoryCollision (f : S → U → S) (s : S) (a b : List U) : Prop := evolve f s a = evolve f s b

theorem evolve_append (f : S → U → S) (s : S) (a b : List U) : evolve f s (a ++ b) = evolve f (evolve f s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons u us ih => exact ih (f s u)
theorem future_equiv_refl (f : S → U → S) (r : S → Y) (s : S) : FutureEquivalent f r s s := by intro h; rfl
theorem future_equiv_trans (f : S → U → S) (r : S → Y) {s t v : S} (h : FutureEquivalent f r s t) (k : FutureEquivalent f r t v) : FutureEquivalent f r s v := by intro us; exact (h us).trans (k us)
theorem future_equiv_step (f : S → U → S) (r : S → Y) (s t : S) (h : FutureEquivalent f r s t) (u : U) : FutureEquivalent f r (f s u) (f t u) := by intro us; exact h (u::us)
theorem collision_irreversible (f : S → U → S) (r : S → Y) (s : S) (a b : List U) (h : HistoryCollision f s a b) (c : List U) : historyReadout f r s (a++c) = historyReadout f r s (b++c) := by unfold historyReadout HistoryCollision at *; rw [evolve_append, evolve_append, h]
def SufficientHistoryRepresentationTarget (f : S → U → S) (r : S → Y) (encode : S → Z) : Prop := ∀ s t, encode s = encode t → FutureEquivalent f r s t

end Knowledge.Foundations.Histories
