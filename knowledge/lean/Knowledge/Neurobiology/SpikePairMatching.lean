import Mathlib

/-!
# One-to-one versus nearest-event temporal credit assignment

Sources / inspiration: MATHLIB, STDP, NERVA-RATEFIX.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.SpikePairMatching

noncomputable section

def delay (pre post : ℕ) : ℕ := post-pre
def inWindow (pre post width : ℕ) : Prop := pre≤post ∧ delay pre post≤width
theorem causal_order (a b w : ℕ) (h : inWindow a b w) : a≤b := h.1
theorem translation_invariant (a b w k : ℕ) : inWindow (a+k) (b+k) w ↔ inWindow a b w := by unfold inWindow delay; omega
theorem distinct_pairs_same_delay (a b k : ℕ) : delay (a+k) (b+k)=delay a b := by unfold delay; omega
def UniquePartner («match» : P → Q) : Prop := Function.Injective «match»
theorem shared_partner_violates_unique (f : P → Q) (a b : P) (h : a≠b) (hf : f a=f b) : ¬ UniquePartner f := by intro hi; exact h (hi hf)

end

end Knowledge.Neurobiology.SpikePairMatching
