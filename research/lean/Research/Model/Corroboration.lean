module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

public section

/-! Inspecting a second signal can separate paired worlds. Counting a copy
twice does not create a new observation. For the probability statements below
we spell out the joint table, so independence is never inferred from names. -/
namespace Research.Corroboration

section Paired

variable {I C : Type} [DecidableEq C]

def hit (answer target : Bool) : ℕ := if answer = target then 1 else 0

private theorem opposite (a y : Bool) : hit a y + hit a (!y) = 1 := by
  cases a <;> cases y <;> rfl

def changed (a b : C) : ℕ := if a = b then 0 else 1

/-- At most one extra hit per pair of distinguishable transcripts. -/
theorem pointwise (f : C → Bool) (x z : C) (y : Bool) :
    hit (f x) y + hit (f z) (!y) ≤ 1 + changed x z := by
  by_cases h : x = z
  · subst z
    simp [opposite, changed]
  · simp only [changed, ite_eq_right h]
    unfold hit
    split <;> split <;> decide

theorem information_budget (s : Finset I) (f : I → C → Bool)
    (x z : I → C) (y : I → Bool) :
    ∑ i ∈ s, (hit (f i (x i)) (y i) + hit (f i (z i)) (!(y i))) ≤
      s.card + ∑ i ∈ s, changed (x i) (z i) := by
  calc
    _ ≤ ∑ i ∈ s, (1 + changed (x i) (z i)) :=
      Finset.sum_le_sum fun i _ => pointwise (f i) _ _ _
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Sharp when each pair is addressable. This decoder knows the table. -/
theorem table_tight (x z : I → C) (y : I → Bool) :
    ∃ f : I → C → Bool, ∀ i, hit (f i (x i)) (y i) + hit (f i (z i)) (!(y i)) =
      1 + changed (x i) (z i) := by
  refine ⟨fun i a => if a = x i then y i else !(y i), ?_⟩
  intro i
  by_cases h : x i = z i
  · simp [h, changed, opposite]
  · simp [h, Ne.symm h, changed, hit]

/-- Identical input views have identical future effects under a fixed policy. -/
theorem duplicate (s : Finset C) (v : C) (h : v ∈ s) (f : Finset C → Bool) :
    f (insert v s) = f s := by rw [Finset.insert_eq_of_mem h]

end Paired

section Local

def weight (up down : ℕ) : ℚ := (up + 1 : ℚ) / (up + down + 2 : ℚ)

theorem normalized (a b : ℕ) : weight a b + weight b a = 1 := by
  unfold weight
  rw [add_comm (b : ℚ) (a : ℚ), ← add_div]
  have h : (0 : ℚ) < a + b + 2 := by positivity
  convert div_self h.ne' using 2
  ring

theorem prefers (a b : ℕ) : weight b a < weight a b ↔ b < a := by
  unfold weight
  rw [add_comm (b : ℚ) (a : ℚ), div_lt_div_iff_of_pos_right (by positivity)]
  simp

/-- After a new positive pair, the remaining gap to one is contracted. -/
theorem positive_step (a b : ℕ) :
    weight (a+1) b - weight a b = (1 - weight a b) / (a + b + 3 : ℚ) := by
  unfold weight
  push_cast
  rw [show (a : ℚ) + 1 + b + 2 = a + b + 3 by ring]
  field_simp
  ring

/-- Without a change detector the old margin sets the revision delay. -/
theorem inertia (a b k : ℕ) :
    weight b (a+k) < weight (a+k) b ↔ b < a+k := prefers _ _

structure Trace where
  yes : ℕ
  no : ℕ
  run : ℕ

/-- In the frame of the proposed direction, run counts consecutive
proposals of this sign. A different direction starts at zero. -/
def step (s : Trace) : Trace :=
  if 2 ≤ s.run ∧ s.yes < s.no then ⟨3, 0, 3⟩
  else ⟨s.yes+1, s.no, min 3 (s.run+1)⟩

theorem third_switch (s : Trace) :
    let t := step (step (step s))
    weight t.no t.yes < weight t.yes t.no := by
  simp only [prefers]
  unfold step
  split_ifs <;> simp_all
  omega

theorem reflected (a b c d : ℕ) :
    weight (a+d) (b+c) + weight (c+b) (d+a) = 1 := by
  rw [add_comm c b, add_comm d a, normalized]

theorem asymmetry_cost :
    weight 1 2 < weight 2 1 ∧ weight 0 7 < weight 7 0 ∧
      weight (2+0) (1+7) < weight (1+7) (2+0) := by
  simp only [prefers]
  decide

end Local

section Observers

def pay (answer : Bool) (t f : ℚ) : ℚ := if answer then t else f

/-- Twice expected hits for equally likely truths, conditional independent
errors and symmetric accuracies p and q. Order of observations is fixed. -/
def pairScore (rule : Bool → Bool → Bool) (p q : ℚ) : ℚ :=
    pay (rule true true) (p*q) ((1-p)*(1-q)) +
    pay (rule true false) (p*(1-q)) ((1-p)*q) +
    pay (rule false true) ((1-p)*q) (p*(1-q)) +
    pay (rule false false) ((1-p)*(1-q)) (p*q)

theorem first_achieves (p q : ℚ) : pairScore (fun a _ => a) p q = 2*p := by
  simp [pairScore, pay]
  ring

private theorem max_pay (a : Bool) {x y u : ℚ} (l : x ≤ u) (r : y ≤ u) :
    pay a x y ≤ u := by unfold pay; split <;> assumption

theorem best_pair (rule : Bool → Bool → Bool) {p q : ℚ}
    (order : q ≤ p) (lo : 1/2 ≤ q) :
    pairScore rule p q ≤ 2*p := by
  have diag : (1-p)*(1-q) ≤ p*q := by linarith
  have off : (1-p)*q ≤ p*(1-q) := by linarith
  unfold pairScore
  have h := add_le_add (add_le_add (add_le_add
    (max_pay (rule true true) le_rfl diag)
    (max_pay (rule true false) le_rfl off))
    (max_pay (rule false true) off le_rfl))
    (max_pay (rule false false) diag le_rfl)
  linarith

def consult (a b : Bool) (extra : Unit → Bool) : Bool :=
  if a = b then a else extra ()

theorem consult_majority (a b c : Bool) :
    consult a b (fun _ => c) = ((a && b) || (a && c) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

def requests (p q : ℚ) := 2 + p*(1-q) + (1-p)*q

theorem saves_half {p q : ℚ} (a : 1/2 ≤ p) (b : 1/2 ≤ q) :
    requests p q ≤ 5/2 := by
  unfold requests
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

def majorityScore (p q r : ℚ) := p*q + p*(1-q)*r + (1-p)*q*r

theorem gain_exact (p q r : ℚ) :
    majorityScore p q r - p = (1-p)*q*r - p*(1-q)*(1-r) := by
  unfold majorityScore
  ring

theorem gain_iff (p q r : ℚ) :
    p < majorityScore p q r ↔ p*(1-q)*(1-r) < (1-p)*q*r := by
  rw [← sub_pos, gain_exact, sub_pos]

theorem copy_majority (a b : Bool) : consult a a (fun _ => b) = a := by
  simp [consult]

/-- This identity does not assume that any observations are independent. -/
def correction (a b c y : Bool) : ℕ :=
  if a ≠ y ∧ b = y ∧ c = y then 1 else 0

theorem net_one (a b c y : Bool) :
    hit (consult a b (fun _ => c)) y + correction a b c (!y) =
      hit a y + correction a b c y := by
  cases a <;> cases b <;> cases c <;> cases y <;> rfl

theorem net_batch {I : Type} (s : Finset I) (a b c y : I → Bool) :
    (∑ i ∈ s, hit (consult (a i) (b i) (fun _ => c i)) (y i)) +
      (∑ i ∈ s, correction (a i) (b i) (c i) (!(y i))) =
    (∑ i ∈ s, hit (a i) (y i)) + ∑ i ∈ s, correction (a i) (b i) (c i) (y i) := by
  simp_rw [← Finset.sum_add_distrib, net_one]

/-- The numbers of newly correct and newly incorrect decisions both
consume the same budget of third observations. -/
theorem revisions_bounded {I : Type} (s : Finset I) (a b c y : I → Bool) :
    (∑ i ∈ s, correction (a i) (b i) (c i) (y i)) +
      (∑ i ∈ s, correction (a i) (b i) (c i) (!(y i))) ≤
        ∑ i ∈ s, changed (a i) (b i) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  cases a i <;> cases b i <;> cases c i <;> cases y i <;> decide

end Observers

section Rectangles

/-- Two diagonal positives and two off-diagonal negatives. A missing
decision or a tie below the required margin counts as a miss. -/
def four (t a b c d : ℚ) : ℕ :=
  (if t ≤ a then 1 else 0) + (if t ≤ -b then 1 else 0) +
  (if t ≤ -c then 1 else 0) + (if t ≤ d then 1 else 0)

/-- This version also allows imperfect summation, provided the actual
four-corner residual is below the cost of four correct decisions. -/
theorem four_margin (t a b c d : ℚ) (small : a - b - c + d < 4 * t) :
    four t a b c d ≤ 3 := by
  unfold four
  split_ifs <;> first | decide | linarith

theorem additive_limit (t r s u v : ℚ) (ht : 0 < t) :
    four t (r+u) (r+v) (s+u) (s+v) ≤ 3 := by
  apply four_margin
  linarith

/-- A single extra address at the last corner can close the gap. -/
theorem one_override :
    ∃ r s u v d : ℚ, four 1 (r+u) (r+v) (s+u) (s+v) = 3 ∧
      four 1 (r+u) (r+v) (s+u) d = 4 := by
  exact ⟨2, 0, -1, -3, 1, by norm_num [four]⟩

/-- One possible additional hit per touched rectangle. This accounting
counts with multiplicity unless a disjoint family is supplied. -/
theorem rectangle_budget {I : Type} (s : Finset I) (t : ℚ)
    (a b c d : I → ℚ) (touched : I → Bool)
    (fallback : ∀ i ∈ s, touched i = false → a i - b i - c i + d i < 4*t) :
    (∑ i ∈ s, four t (a i) (b i) (c i) (d i)) ≤
      3 * s.card + ∑ i ∈ s, (if touched i then 1 else 0 : ℕ) := by
  calc
    _ ≤ ∑ i ∈ s, (3 + (if touched i then 1 else 0 : ℕ)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      cases h : touched i with
      | false => exact four_margin _ _ _ _ _ (fallback i hi h)
      | true =>
        unfold four
        simp only [ite_true]
        split_ifs <;> decide
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]

end Rectangles

end Research.Corroboration
