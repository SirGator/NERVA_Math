import Mathlib

/-!
# Context, compartments and realizability of local learning

Sources / inspiration: NERVA-COUPLING, DENDRITES, INFOMORPHIC.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.CrossDomain.LocalInformationChains

def LocalRealizable (observe : S → L) (desired : S → D) : Prop := ∃ rule : L → D, ∀ s, rule (observe s) = desired s
def expandedView (a : S → A) (b : S → B) (s : S) : A × B := (a s,b s)
def ContextResolves (a : S → A) (b : S → B) (desired : S → D) : Prop := ∀ x y, a x = a y → desired x ≠ desired y → b x ≠ b y

theorem local_expansion_preserves_realizability (a : S → A) (b : S → B) (d : S → D) (h : LocalRealizable a d) : LocalRealizable (expandedView a b) d := by obtain ⟨f,hf⟩ := h; exact ⟨fun p => f p.1,hf⟩
theorem expanded_collision_impossible (a : S → A) (b : S → B) (d : S → D) (x y : S) (ha : a x = a y) (hb : b x = b y) (hd : d x ≠ d y) : ¬ LocalRealizable (expandedView a b) d := by
  rintro ⟨f,hf⟩; apply hd; rw [← hf x,← hf y]; simp [expandedView,ha,hb]
theorem context_must_resolve (a : S → A) (b : S → B) (d : S → D) (h : LocalRealizable (expandedView a b) d) : ContextResolves a b d := by intro x y ha hd hb; exact expanded_collision_impossible a b d x y ha hb hd h
def MinimalContextTarget (a : S → A) (b : S → B) (d : S → D) : Prop := LocalRealizable (expandedView a b) d ∧ ¬ LocalRealizable a d

end Knowledge.CrossDomain.LocalInformationChains
