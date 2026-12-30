module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Changing the reference by one character

The same deterministic predictor answers two requests with different targets.
The representation may include all context and state, provided it is computed
without access to the targets. If the two requests become indistinguishable,
at most one answer is correct. The counting results need no independence.
-/

namespace NERVA.Token.ReferenceSwitch

variable {Q A S I : Type*}

/-- A controlled change of the requested name, including both correct complete responses. -/
structure Pair (Q A : Type*) where
  left : Q
  right : Q
  first : A
  second : A
  different : first ≠ second

variable [DecidableEq A]

def hits (p : Pair Q A) (f : Q → A) : ℕ :=
  (if f p.left = p.first then 1 else 0) + (if f p.right = p.second then 1 else 0)

def both (p : Pair Q A) (f : Q → A) : ℕ :=
  if f p.left = p.first ∧ f p.right = p.second then 1 else 0

theorem hits_le (p : Pair Q A) (f : Q → A) :
    hits p f ≤ 1 + both p f := by
  by_cases a : f p.left = p.first <;> by_cases b : f p.right = p.second <;>
    simp [hits, both, a, b]

/-- Every jointly correct response witnesses some preserved distinction. -/
theorem distinguishes (p : Pair Q A) (read : S → A) (encode : Q → S)
    (ok : both p (read ∘ encode) = 1) : encode p.left ≠ encode p.right := by
  intro same
  simp [both] at ok
  apply p.different
  exact ok.1.symm.trans ((congrArg read same).trans ok.2)

theorem lost_distinction (p : Pair Q A) (read : S → A) (encode : Q → S)
    (same : encode p.left = encode p.right) : both p (read ∘ encode) = 0 := by
  unfold both
  split
  · rename_i h
    exact (p.different (h.1.symm.trans ((congrArg read same).trans h.2))).elim
  · rfl

/-- Choose the left name at a tie. The key may be just one position of the name. -/
def byKey [DecidableEq S] (key : Q → S) (left : Q) (a b : A) (requested : Q) : A :=
  if key requested = key left then a else b

omit [DecidableEq A] in
theorem equal_targets [DecidableEq S] (key : Q → S) (left requested : Q) (a : A) :
    byKey key left a a requested = a := by
  simp [byKey]

/-- The comparator reaches the upper bound in both cases for different targets. -/
theorem exact_key [DecidableEq S] (p : Pair Q A) (key : Q → S) :
    let f := byKey key p.left p.first p.second
    hits p f = (if key p.left = key p.right then 1 else 2) ∧
      both p f = (if key p.left = key p.right then 0 else 1) := by
  by_cases same : key p.left = key p.right
  · simp [hits, both, byKey, same, p.different]
  · simp [hits, both, byKey, same, Ne.symm same]

/-- Count four opposed pairs per group. Eight other requests per group can all succeed. -/
theorem panel (pairs : Finset I) (question : I → Pair Q A) (f : Q → A)
    {groups other : ℕ} (size : pairs.card = 4 * groups) (rest : other ≤ 8 * groups) :
    other + ∑ i ∈ pairs, hits (question i) f ≤
        12 * groups + ∑ i ∈ pairs, both (question i) f := by
  have bound : (∑ i ∈ pairs, hits (question i) f) ≤
      ∑ i ∈ pairs, (1 + both (question i) f) :=
    Finset.sum_le_sum fun i _ => hits_le (question i) f
  rw [Finset.sum_add_distrib] at bound
  simp [size] at bound
  omega

/-- In a stratum where the predictor cannot see the character that changed, accuracy is ≤ 3/4. -/
theorem omitted (pairs : Finset I) (question : I → Pair Q A) (read : S → A) (encode : Q → S)
    {groups other : ℕ} (size : pairs.card = 4 * groups) (rest : other ≤ 8 * groups)
    (same : ∀ i ∈ pairs, encode (question i).left = encode (question i).right) :
    other + ∑ i ∈ pairs, hits (question i) (read ∘ encode) ≤ 12 * groups := by
  have bound := panel pairs question (read ∘ encode) size rest
  have zero : (∑ i ∈ pairs, both (question i) (read ∘ encode)) = 0 :=
    Finset.sum_eq_zero fun i hi => lost_distinction (question i) read encode (same i hi)
  simpa [zero] using bound

/-- Meeting 90% on the 16 critical groups requires at least 39 of their 64 opposed pairs. -/
theorem minimum_switches {hits switches : ℕ}
    (bound : hits ≤ 12 * 16 + switches) (target : 9 * (16 * 16) ≤ 10 * hits) :
    39 ≤ switches := by
  omega

/-- A fixed one-letter comparator can miss every critical group yet pass both pooled goals. -/
theorem pooled_example :
    let correct := 112 * 16 + 16 * 12
    let complete := 112
    correct = 1984 ∧ 32 * correct = 31 * 2048 ∧
      10 * correct ≥ 9 * 2048 ∧ 4 * complete ≥ 128 ∧ 10 * (16 * 12) < 9 * (16 * 16) := by
  decide

end NERVA.Token.ReferenceSwitch
