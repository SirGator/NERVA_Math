import Mathlib

/-!
# Finite information, entropy, redundancy and synergy

Sources / inspiration: SHANNON, INFOMORPHIC, MATHLIB.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Mathematics.Information

def CollisionFree (encode : X → Z) : Prop := Function.Injective encode

def Lossless (encode : X → Z) (decode : Z → X) : Prop := ∀ x, decode (encode x) = x

def HasCollision (encode : X → Z) : Prop := ∃ x y, x ≠ y ∧ encode x = encode y

noncomputable def entropyTerm (p : ℝ) : ℝ := if p = 0 then 0 else -p * Real.log p / Real.log 2

noncomputable def entropy [Fintype X] (p : X → ℝ) : ℝ := ∑ x, entropyTerm (p x)

def ProbabilityMass [Fintype X] (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def marginalLeft [Fintype Y] (p : X × Y → ℝ) (x : X) : ℝ := ∑ y, p (x,y)

noncomputable def marginalRight [Fintype X] (p : X × Y → ℝ) (y : Y) : ℝ := ∑ x, p (x,y)

noncomputable def mutualInformation [Fintype X] [Fintype Y] (p : X × Y → ℝ) : ℝ :=
  entropy (marginalLeft p) + entropy (marginalRight p) - entropy p

def Independent [Fintype X] [Fintype Y] (p : X × Y → ℝ) : Prop := ∀ x y, p (x,y) = marginalLeft p x * marginalRight p y

noncomputable def stateBits (n : ℕ) : ℝ := Real.log n / Real.log 2

theorem lossless_injective (e : X → Z) (d : Z → X) (h : Lossless e d) : Function.Injective e := by
  intro x y he; rw [← h x, ← h y, he]

theorem collision_impossible_lossless (e : X → Z) (d : Z → X) (h : HasCollision e) : ¬ Lossless e d := by
  rintro hl; obtain ⟨x,y,hne,he⟩ := h; exact hne (lossless_injective e d hl he)

theorem finite_capacity [Fintype X] [Fintype Z] (e : X → Z) (d : Z → X) (h : Lossless e d) :
    Fintype.card X ≤ Fintype.card Z := Fintype.card_le_of_injective e (lossless_injective e d h)

theorem postprocessing_cannot_split (e : X → Z) (g : Z → Y) (x y : X) (h : e x = e y) : g (e x) = g (e y) := by rw [h]

theorem entropy_term_zero : entropyTerm 0 = 0 := by simp [entropyTerm]

theorem entropy_term_one : entropyTerm 1 = 0 := by simp [entropyTerm]

def EntropyNonnegativeClaim [Fintype X] (p : X → ℝ) : Prop := ProbabilityMass p → 0 ≤ entropy p

def EntropyCapacityClaim [Fintype X] [Nonempty X] (p : X → ℝ) : Prop := ProbabilityMass p → entropy p ≤ stateBits (Fintype.card X)

def MutualInformationNonnegativeClaim [Fintype X] [Fintype Y] (p : X × Y → ℝ) : Prop := ProbabilityMass p → 0 ≤ mutualInformation p

def IndependenceZeroMIClaim [Fintype X] [Fintype Y] (p : X × Y → ℝ) : Prop := ProbabilityMass p → Independent p → mutualInformation p = 0

/-- PID bookkeeping; no unique decomposition is assumed. -/
structure PID where
  redundancy : ℝ
  uniqueLeft : ℝ
  uniqueRight : ℝ
  synergy : ℝ

def PIDConsistent (v : PID) (iLeft iRight iJoint : ℝ) : Prop :=
  iLeft = v.redundancy + v.uniqueLeft ∧ iRight = v.redundancy + v.uniqueRight ∧
  iJoint = v.redundancy + v.uniqueLeft + v.uniqueRight + v.synergy

theorem pid_balance (v : PID) (a b c : ℝ) (h : PIDConsistent v a b c) : c-a-b = v.synergy-v.redundancy := by
  rcases h with ⟨h₁,h₂,h₃⟩; linarith

end Knowledge.Mathematics.Information
