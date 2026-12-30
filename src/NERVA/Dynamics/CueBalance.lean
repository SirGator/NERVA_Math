module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# What can an incidental cue predict without the content?

Classify a binary response using only the observed cue class. Multiplicities
are counts of training examples, so repeated lessons have their full weight.
No neural separability or optimization assumption is made.
-/

@[expose] public section
namespace NERVA.Dynamics.CueBalance

variable {ι : Type*} (cues : Finset ι) (neg pos : ι → ℕ)

/-- Number of correct binary decisions made using the cue alone. -/
def correct (predict : ι → Bool) : ℕ :=
  ∑ i ∈ cues, if predict i then pos i else neg i

def total : ℕ := ∑ i ∈ cues, (neg i + pos i)

def imbalance : ℕ := ∑ i ∈ cues, (max (neg i) (pos i) - min (neg i) (pos i))

/-- The ceiling is attained by choosing a more frequent label per cue.
Either label is optimal in case of a tie. -/
def majority (i : ι) : Bool := decide (neg i ≤ pos i)

theorem maximal (predict : ι → Bool) :
    correct cues neg pos predict ≤ correct cues neg pos (majority neg pos) := by
  apply Finset.sum_le_sum
  intro i _
  simp only [majority, decide_eq_true_eq]
  split <;> split <;> omega

/-- Twice the optimum equals sample count plus total absolute imbalance. -/
theorem ceiling :
    2 * correct cues neg pos (majority neg pos) =
      total cues neg pos + imbalance cues neg pos := by
  unfold correct total imbalance
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [majority, decide_eq_true_eq]
  split <;> omega

theorem upper (predict : ι → Bool) :
    2 * correct cues neg pos predict ≤ total cues neg pos + imbalance cues neg pos := by
  rw [← ceiling]
  exact Nat.mul_le_mul_left _ (maximal cues neg pos predict)

/-- Balancing the marginal label counts need not suffice. The counts
must agree within each cue for every cue-based decision to score at most half. -/
theorem no_advantage_iff :
    (∀ predict, 2 * correct cues neg pos predict ≤ total cues neg pos) ↔
      ∀ i ∈ cues, neg i = pos i := by
  have eq := ceiling cues neg pos
  constructor
  · intro h i hi
    have le := h (majority neg pos)
    have one : max (neg i) (pos i) - min (neg i) (pos i) ≤ imbalance cues neg pos :=
      Finset.single_le_sum (f := fun j => max (neg j) (pos j) - min (neg j) (pos j))
        (fun _ _ => Nat.zero_le _) hi
    omega
  · intro h predict
    have z : imbalance cues neg pos = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [h i hi]
    have le := upper cues neg pos predict
    omega

/-- With both classes of examples at every cue, a deterministic cue-only
mapping cannot fit them all. The formula also covers unused cue values. -/
theorem mistakes :
    total cues neg pos - correct cues neg pos (majority neg pos) =
      ∑ i ∈ cues, min (neg i) (pos i) := by
  have h : total cues neg pos =
      correct cues neg pos (majority neg pos) + ∑ i ∈ cues, min (neg i) (pos i) := by
    unfold total correct
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [majority, decide_eq_true_eq]
    split <;> omega
  omega

/-- Even in an unbalanced corpus the best cue-based rule cannot improve
on the constant negative label exactly when positive examples never have
a strict majority at any cue. -/
theorem no_gain_over_negative_iff :
    (∀ predict, correct cues neg pos predict ≤ correct cues neg pos (fun _ => false)) ↔
      ∀ i ∈ cues, pos i ≤ neg i := by
  have splitScore : correct cues neg pos (majority neg pos) =
      correct cues neg pos (fun _ => false) + ∑ i ∈ cues, (pos i - neg i) := by
    unfold correct
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [majority, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    split <;> omega
  constructor
  · intro h i hi
    have le := h (majority neg pos)
    have one : pos i - neg i ≤ ∑ j ∈ cues, (pos j - neg j) :=
      Finset.single_le_sum (f := fun j => pos j - neg j) (fun _ _ => Nat.zero_le _) hi
    omega
  · intro h predict
    apply Finset.sum_le_sum
    intro i hi
    simp only [Bool.false_eq_true, ↓reduceIte]
    have := h i hi
    split <;> omega

end NERVA.Dynamics.CueBalance
