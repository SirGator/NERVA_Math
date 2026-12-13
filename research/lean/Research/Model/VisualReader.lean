module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! Visual transitions, blank-sensitive serial output and the effect of
integer projection. The learned hidden features are inputs to these results. -/
namespace Research.VisualReader

/-- Number of dark-level thresholds reached in a column. -/
def levels : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => levels k x + if 16+32*k ≤ x then 1 else 0

def crossing (threshold before now : ℕ) : ℤ :=
  if before < threshold ∧ threshold ≤ now then 1
  else if now < threshold ∧ threshold ≤ before then -1
  else 0

def net : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | k+1, a, b => net k a b + crossing (16+32*k) a b

theorem level_count (k x : ℕ) : levels k x = min k ((x+16)/32) := by
  induction k with
  | zero => simp [levels]
  | succ k ih =>
    rw [levels, ih]
    split <;> omega

theorem pixel_error (x : ℕ) (byte : x ≤ 255) :
    32*levels 8 x ≤ x + 16 ∧ x ≤ 32*levels 8 x + 15 := by
  rw [level_count]
  omega

theorem net_count (k a b : ℕ) : net k a b = (levels k b : ℤ) - levels k a := by
  induction k with
  | zero => simp [levels,net]
  | succ k ih =>
    rw [net, ih, levels, levels]
    unfold crossing
    split_ifs <;> omega

def scan (previous : ℕ) (state : ℤ) : List ℕ → List ℤ
  | [] => []
  | x :: xs =>
    let next := state + net 8 previous x
    next :: scan x next xs

theorem integration (a : ℕ) (xs : List ℕ) :
    scan a (levels 8 a) xs = xs.map (fun x => (levels 8 x : ℤ)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [scan, List.map_cons, net_count]
    have h : (levels 8 a : ℤ) + (levels 8 x - (levels 8 a : ℤ)) = levels 8 x := by omega
    rw [h, ih]

theorem from_dark (xs : List ℕ) :
    scan 0 0 xs = xs.map (fun x => (levels 8 x : ℤ)) := by
  simpa only [show (levels 8 0 : ℤ) = 0 by decide] using integration 0 xs

theorem raster (xs : List ℕ) (byte : ∀ x ∈ xs, x ≤ 255) :
    scan 0 0 xs = xs.map (fun x => (((x+16)/32 : ℕ) : ℤ)) := by
  rw [from_dark]
  apply List.map_congr_left
  intro x hx
  have := byte x hx
  rw [level_count]
  omega

theorem lost_information (a : ℕ) : net 8 a 16 = net 8 a 47 ∧ 16 ≠ (47:ℕ) := by
  rw [net_count, net_count, level_count, level_count, level_count]
  omega

/-- A window contains only the signed changes, without its initial level. -/
def changes : ℕ → List ℕ → List ℤ
  | _, [] => []
  | a, b :: xs => net 8 a b :: changes b xs

def finalLevel : ℕ → List ℕ → ℕ
  | a, [] => levels 8 a
  | _, b :: xs => finalLevel b xs

theorem recover (a : ℕ) (xs : List ℕ) :
    (levels 8 a : ℤ) + (changes a xs).sum = finalLevel a xs := by
  induction xs generalizing a with
  | nil => simp [changes, finalLevel]
  | cons b xs ih =>
    simp only [changes, finalLevel, List.sum_cons, net_count]
    have := ih b
    omega

theorem flat_window (a n : ℕ) :
    changes a (List.replicate n a) = List.replicate n 0 ∧
    finalLevel a (List.replicate n a) = levels 8 a := by
  induction n with
  | zero => simp [changes, finalLevel]
  | succ n ih =>
    simp only [List.replicate_succ, changes, finalLevel, net_count, sub_self, ih, and_self]

theorem final_bound (a : ℕ) (xs : List ℕ) : finalLevel a xs ≤ 8 := by
  induction xs generalizing a with
  | nil => simp [finalLevel, level_count]
  | cons b xs ih => exact ih b

/-- Sharp worst-case error when the state at the left edge is unknown. -/
theorem window_bound (n r : ℕ) :
    (∃ estimate : List ℤ → ℤ, ∀ a ≤ 255, ∀ xs : List ℕ, xs.length = n →
      (∀ x ∈ xs, x ≤ 255) → |estimate (changes a xs) - finalLevel a xs| ≤ (r : ℤ))
    ↔ 4 ≤ r := by
  constructor
  · rintro ⟨estimate, h⟩
    have low := h 0 (by decide) (List.replicate n 0) (by simp) (by simp)
    have high := h 255 (by decide) (List.replicate n 255) (by simp) (by simp)
    rw [(flat_window _ _).1, (flat_window _ _).2, level_count, abs_le] at low high
    omega
  · intro hr
    refine ⟨fun _ => 4, ?_⟩
    intro a _ xs _ _
    have := final_bound a xs
    change |(4 : ℤ) - finalLevel a xs| ≤ (r : ℤ)
    rw [abs_le]
    omega

/-- The state alphabet needs exactly nine symbols per independent row when
the decoder receives only the saved state and a window of signed changes. -/
theorem state_bound (n size : ℕ) :
    (∃ save : ℕ → Fin size, ∃ readout : Fin size → List ℤ → ℤ,
      ∀ a ≤ 255, ∀ xs : List ℕ, xs.length = n → (∀ x ∈ xs, x ≤ 255) →
        readout (save a) (changes a xs) = finalLevel a xs)
    ↔ 9 ≤ size := by
  constructor
  · rintro ⟨save, readout, h⟩
    have witness (i : Fin 9) :
        readout (save (31*i.val)) (List.replicate n 0) = (i.val : ℤ) := by
      have byte : 31*i.val ≤ 255 := by omega
      have hi := h _ byte (List.replicate n (31*i.val)) (by simp) (by simp [byte])
      rw [(flat_window _ _).1, (flat_window _ _).2, level_count] at hi
      omega
    have inj : Function.Injective (fun i : Fin 9 => save (31*i.val)) := by
      intro i j eq
      have same := witness i
      change save (31*i.val) = save (31*j.val) at eq
      rw [eq, witness j] at same
      exact Fin.ext (by omega)
    simpa using Fintype.card_le_of_injective _ inj
  · intro enough
    refine ⟨fun a => ⟨levels 8 a, by rw [level_count]; omega⟩,
      fun i ds => (i.val : ℤ) + ds.sum, ?_⟩
    intro a _ xs _ _
    exact recover a xs

section Order
variable {α : Type} [DecidableEq α]

/-- None is the blank class. The last class is remembered even for blanks. -/
def decode (p : Option α) : List (Option α) → List α
  | [] => []
  | none :: rest => decode none rest
  | some x :: rest =>
    if p = some x then decode (some x) rest else x :: decode (some x) rest

/-- A blank must separate successive equal symbols. -/
def need (p : Option α) : List α → ℕ
  | [] => 0
  | x :: xs => (if p = some x then 2 else 1) + need (some x) xs

def encode (p : Option α) : List α → List (Option α)
  | [] => []
  | x :: xs => (if p = some x then [none, some x] else [some x]) ++ encode (some x) xs

theorem repeated (x : α) : decode none [some x, some x] = [x] ∧
    decode none [some x, none, some x] = [x,x] := by simp [decode]

theorem reset_bound (p : Option α) (xs : List α) : need p xs ≤ need none xs + 1 := by
  cases xs with
  | nil => simp [need]
  | cons x xs =>
    simp only [need]
    split_ifs <;> omega

theorem lower (p : Option α) (path : List (Option α)) :
    need p (decode p path) ≤ path.length := by
  induction path generalizing p with
  | nil => simp [decode,need]
  | cons head path ih =>
    rw [List.length_cons]
    cases head with
    | none =>
      rw [decode]
      have := reset_bound p (decode none path)
      have := ih none
      omega
    | some x =>
      by_cases h : p = some x
      · subst p
        simp only [decode, ite_true]
        exact Nat.le_succ_of_le (ih _)
      · rw [decode, ite_eq_right h, need, ite_eq_right h]
        have := ih (some x)
        omega

theorem exact_length (p : Option α) (xs : List α) :
    (encode p xs).length = need p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p = some x <;> simp [encode,need,h,ih] <;> omega

theorem round_trip (p : Option α) (xs : List α) (k : ℕ) :
    decode p (encode p xs ++ List.replicate k none) = xs := by
  induction xs generalizing p with
  | nil =>
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [encode, List.nil_append, List.replicate_succ, decode]
      exact ih none
  | cons x xs ih =>
    by_cases h : p = some x <;> simp [encode,decode,h,ih]

theorem feasible (p : Option α) (xs : List α) (n : ℕ) :
    (∃ path : List (Option α), path.length = n ∧ decode p path = xs) ↔ need p xs ≤ n := by
  constructor
  · rintro ⟨path,rfl,rfl⟩
    exact lower p path
  · intro h
    refine ⟨encode p xs ++ List.replicate (n - need p xs) none, ?_, round_trip _ _ _⟩
    rw [List.length_append, List.length_replicate, exact_length]
    omega

theorem width (xs : List α) (cols : ℕ) :
    (∃ path : List (Option α), path.length = (cols+2)/3 ∧ decode none path = xs)
      ↔ 3*need none xs ≤ cols+2 := by
  rw [feasible]
  omega

end Order

section Projection

/-- x and w are the rounded values. Both inputs are in the fixed point
scale of the corresponding operand. Costs are in quarter score units. -/
def cost (x w : ℚ) : ℚ := 2*|x| + 2*|w| + 1

theorem product_error (x w u v : ℚ) (hx : |u-x| ≤ 1/2) (hw : |v-w| ≤ 1/2) :
    4*|u*v-x*w| ≤ cost x w := by
  have one : |u| ≤ 1/2 + |x| := by
    calc
      |u| = |u-x+x| := by rw [sub_add_cancel]
      _ ≤ |u-x| + |x| := abs_add_le _ _
      _ ≤ _ := add_le_add_left hx _
  have bound : |u*v-x*w| ≤ (1/2 + |x|)*(1/2) + (1/2)*|w| := by
    calc
      |u*v-x*w| = |u*(v-w) + (u-x)*w| := by congr 1; ring
      _ ≤ |u*(v-w)| + |(u-x)*w| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul one hw (abs_nonneg _) (by linarith [abs_nonneg x]))
          (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  unfold cost
  linarith

variable {ι : Type} [Fintype ι]

def total (x w : ι → ℚ) (b : ℚ) := b + ∑ i, x i * w i

def budget (x w : ι → ℚ) := 2 + ∑ i, cost (x i) (w i)

theorem projection_error (x w u v : ι → ℚ) (b a : ℚ)
    (hx : ∀ i, |u i-x i| ≤ 1/2) (hw : ∀ i, |v i-w i| ≤ 1/2) (hb : |a-b| ≤ 1/2) :
    4*|total u v a - total x w b| ≤ budget x w := by
  have bound : 4*(∑ i, |u i * v i - x i * w i|) ≤ ∑ i, cost (x i) (w i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => product_error _ _ _ _ (hx i) (hw i))
  have sum_bound := Finset.abs_sum_le_sum_abs (fun i => u i * v i - x i * w i) Finset.univ
  rw [Finset.sum_sub_distrib] at sum_bound
  unfold total budget
  rw [add_sub_add_comm]
  have h := abs_add_le (a-b) ((∑ i, u i * v i) - ∑ i, x i * w i)
  linarith

theorem comparison (s t u v a b : ℚ) (hs : 4*|u-s| ≤ a) (ht : 4*|v-t| ≤ b)
    (margin : a+b < 4*(s-t)) : v < u := by
  linarith [neg_le_abs (u-s),le_abs_self (v-t)]

theorem stable {κ : Type} (s u a : κ → ℚ) (best : κ)
    (bounded : ∀ i, 4*|u i-s i| ≤ a i)
    (margin : ∀ i, i ≠ best → a best+a i < 4*(s best-s i)) :
    ∀ i, i ≠ best → u i < u best := by
  intro i hi
  exact comparison _ _ _ _ _ _ (bounded best) (bounded i) (margin i hi)

theorem no_overflow (x w : ι → ℤ) (b : ℤ)
    (state : ∀ i, |x i| ≤ 16384)
    (mass : 16384 * (∑ i, |w i|) + |b| ≤ 2147483647) :
    |b + ∑ i, x i * w i| ≤ 2147483647 := by
  have bound : (∑ i, |x i * w i|) ≤ 16384 * ∑ i, |w i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (state i) (abs_nonneg _)
  have hs := Finset.abs_sum_le_sum_abs (fun i => x i * w i) Finset.univ
  have h := abs_add_le b (∑ i, x i * w i)
  omega

end Projection

end Research.VisualReader
