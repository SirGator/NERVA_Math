import Research.Model.FastMemory
import Mathlib.Data.Fintype.BigOperators

/-! A bounded trace with two possible read directions. Discrete controller
and signed decay are separate contracts. Neither visual recognition nor
the physical LIF threshold is an axiom of the model. -/
namespace Research.WorkingMemory

variable {α : Type}

def enqueue (xs : List α) (x : α) : List α :=
  (if 8 ≤ xs.length then xs.tail else xs) ++ [x]

theorem write_order (xs ys : List α) (cap : xs.length + ys.length ≤ 8) :
    ys.foldl enqueue xs = xs ++ ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.length_cons] at cap
    have h : ¬8 ≤ xs.length := by omega
    rw [List.foldl_cons, enqueue, ite_eq_right h, ih]
    · simp
    · simp only [List.length_append, List.length_singleton]
      omega

theorem overflow (x y : α) (xs : List α) (h : xs.length = 7) :
    enqueue (x :: xs) y = xs ++ [y] := by
  simp [enqueue, h]

inductive Cue | earliest | latest | discard

def orient (cue : Cue) (xs : List α) : List α :=
  match cue with
  | .earliest => xs
  | .latest => xs.reverse
  | .discard => []

theorem twice (cue : Cue) (xs : List α) (h : cue ≠ .discard) :
    orient cue (orient cue xs) = xs := by
  cases cue <;> simp_all [orient]

/-- At each tick only the selected end is popped. The remaining queue
stays in its original orientation. Silence contributes no letter. -/
def play (cue : Cue) (xs : List α) : ℕ → List α
  | 0 => []
  | t+1 =>
    match orient cue xs with
    | [] => []
    | x :: rest => x :: play cue (orient cue rest) t

theorem read_order (cue : Cue) (xs : List α) (t : ℕ) :
    play cue xs t = (orient cue xs).take t := by
  induction t generalizing xs with
  | zero => simp [play]
  | succ t ih =>
    rw [play]
    cases he : orient cue xs with
    | nil => simp
    | cons x ys =>
      have active : cue ≠ .discard := by
        intro h
        simp [h, orient] at he
      simp [ih, twice cue ys active]

theorem complete (cue : Cue) (xs : List α) (t : ℕ) (cap : xs.length ≤ 8) (time : 8 ≤ t) :
    play cue (xs.foldl enqueue []) t = orient cue xs := by
  rw [write_order _ _ (by simpa using cap), List.nil_append, read_order]
  apply List.take_of_length_le
  cases cue <;> simp [orient] <;> omega

theorem need_cue (xs out : List α) (h : xs ≠ xs.reverse) :
    out ≠ orient .earliest xs ∨ out ≠ orient .latest xs := by
  by_cases e : out = xs
  · exact Or.inr (e ▸ h)
  · exact Or.inl e

/-- A deterministic decoder must have access to distinct states for
distinct words under the same copy cue. Includes the state of the core. -/
theorem distinguish {β : Type} (store : α → β) (recover : β → α)
    (ok : ∀ x, recover (store x) = x) : Function.Injective store :=
  Function.LeftInverse.injective (show Function.LeftInverse recover store from ok)

theorem capacity {β : Type} [Fintype β] (store : (Fin 8 → Fin 26) → β)
    (recover : β → Fin 8 → Fin 26) (ok : ∀ x, recover (store x) = x) :
    208827064576 ≤ Fintype.card β := by
  have bound := Fintype.card_le_of_injective store (distinguish store recover ok)
  rw [Fintype.card_pi_const, Fintype.card_fin] at bound
  exact bound

theorem bits {n : ℕ} (h : 208827064576 ≤ 2^n) : 38 ≤ n := by
  by_contra! e
  have h' : (2:ℕ)^n ≤ 2^37 := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at h'
  omega

/-- The Rust update rounds signed quotients toward zero. -/
def decay (x : ℤ) := if 0 ≤ x then (63*x)/64 else -((63*(-x))/64)

def after (x : ℤ) : ℕ → ℤ
  | 0 => x
  | t+1 => after (decay x) t

theorem rounding (x : ℤ) :
    63*x - 63 ≤ 64*decay x ∧ 64*decay x ≤ 63*x + 63 := by
  unfold decay
  split <;> omega

theorem one_tick (a b k : ℤ) (small : k ≤ 126) (gap : k+4 ≤ b-a) :
    k ≤ decay b - decay a := by
  have ha := rounding a
  have hb := rounding b
  omega

theorem horizon (a b : ℤ) (t : ℕ) (time : t ≤ 32) (gap : 1+4*(t:ℤ) ≤ b-a) :
    after a t < after b t := by
  induction t generalizing a b with
  | zero => simp only [after]; omega
  | succ t ih =>
    apply ih _ _ (by omega)
    apply one_tick <;> omega

theorem preserve (v : Fin 26 → ℤ) (winner : Fin 26)
    (margin : ∀ j, j ≠ winner → 129 ≤ v winner - v j) (t : ℕ) (time : t ≤ 32) :
    ∀ j, j ≠ winner → after (v j) t < after (v winner) t := by
  intro j hj
  apply horizon _ _ _ time
  have := margin j hj
  omega

theorem window (later delay emitted : ℕ)
    (cap : later ≤ 7) (gap : delay ≤ 16) (count : emitted ≤ 8) :
    later + delay + 1 + emitted ≤ 32 := by omega

end Research.WorkingMemory
