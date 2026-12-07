import Mathlib

/-!
# Content addressing, margins and robustness

Sources / inspiration: HOPFIELD, NERVA-DEFERRED.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ArtificialIntelligence.AssociativeRecall

def StrictWinner (score : I → ℝ) (target : I) (margin : ℝ) : Prop := ∀ i, i ≠ target → score i+margin ≤ score target
def ScorePerturbation (a b : I → ℝ) (ε : ℝ) : Prop := ∀ i, |a i-b i| ≤ ε
def NativeRecall (read : S → Q → I) (s : S) (mapping : Q → I) : Prop := ∀ q, read s q = mapping q
def AssociationSet (read : S → Q → I) (s : S) (pairs : Set (Q × I)) : Prop := ∀ p ∈ pairs, read s p.1 = p.2

theorem winner_unique (score : I → ℝ) (a b : I) (m : ℝ) (hm : 0 < m) (ha : StrictWinner score a m) (hb : StrictWinner score b m) : a = b := by
  by_contra h
  have h1 := ha b (Ne.symm h)
  have h2 := hb a h
  linarith
theorem winner_robust (a b : I → ℝ) (t : I) (m ε : ℝ) (h : StrictWinner a t m) (hp : ScorePerturbation a b ε) : StrictWinner b t (m-2*ε) := by
  intro i hi
  have h1 := (abs_le.mp (hp i)).1
  have h2 := (abs_le.mp (hp t)).2
  have h3 := h i hi
  linarith
theorem incompatible_associations (r : S → Q → I) (s : S) (q : Q) (a b : I) (h : a ≠ b) : ¬ AssociationSet r s ({(q,a),(q,b)} : Set (Q × I)) := by
  intro hr; apply h
  exact (hr (q,a) (by simp)).symm.trans (hr (q,b) (by simp))
theorem recall_implies_injective_when_readout (r : S → Q → I) (s : S) (f : Q → I) (h : NativeRecall r s f) (hf : Function.Injective f) : Function.Injective (r s) := by intro a b he; apply hf; rw [← h a,← h b,he]
def NoiseRobustRecallTarget (r : S → Q → I) (s : S) (noise : Q → Set Q) (t : Q → I) : Prop := ∀ q p, p ∈ noise q → r s p = t q

end Knowledge.ArtificialIntelligence.AssociativeRecall
