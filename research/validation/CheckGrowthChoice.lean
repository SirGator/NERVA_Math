import Mathlib.Data.List.Sort
import Mathlib.Order.Prod.Lex.Basic

/-! Incoming growth uses the first eligible candidate under a fixed priority.
The score type represents the order of already computed scores. Eligibility,
floating-point evaluation and completeness of the spatial index are separate
obligations. Equal keys may label distinct candidate records. -/

namespace Research.GrowthChoice

variable {α β : Type*} [LinearOrder β] (key : α → β)

/-- Keep the earlier candidate when both keys compare equal. -/
def best (a b : α) : α := if key a ≤ key b then a else b

/-- Initialise from the first record and scan the rest once. -/
def stream : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (best key) x)

private theorem stream_cons (x : α) (xs : List α) :
    stream key (x :: xs) = some ((stream key xs).elim x (best key x)) := by
  have : Std.Associative (best key) := by
    constructor
    intro a b c
    by_cases ab : key a ≤ key b <;> by_cases bc : key b ≤ key c
    · simp [best, ab, bc, ab.trans bc]
    · simp [best, ab, bc]
    · simp [best, ab, bc]
    · simp [best, ab, bc, not_le.mpr ((lt_of_not_ge bc).trans (lt_of_not_ge ab))]
  cases xs <;> simp [stream, List.foldl_assoc]

/-- A left-to-right scan returns exactly the first record of the stable full
ranking, including on empty input and when a minimum occurs more than once. -/
theorem stream_eq_sorted_head (xs : List α) :
    stream key xs = (xs.mergeSort (fun a b => decide (key a ≤ key b))).head? := by
  let le := fun a b => decide (key a ≤ key b)
  have tr : ∀ a b c, le a b → le b c → le a c := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have tot : ∀ a b, le a b || le b a := by
    simpa [le] using fun a b => le_total (key a) (key b)
  induction xs with
  | nil => simp [stream]
  | cons x xs ih =>
    obtain ⟨before, after, hx, ht, earlier⟩ := List.mergeSort_cons tr tot x xs
    have sorted := List.pairwise_mergeSort tr tot (x :: xs)
    rw [hx] at sorted
    rw [stream_cons, ih, ht, hx]
    cases before with
    | nil =>
      cases after with
      | nil => rfl
      | cons y ys =>
        have h : key x ≤ key y := of_decide_eq_true
          (List.rel_of_pairwise_cons sorted List.mem_cons_self)
        simp [best, h]
    | cons y ys =>
      have h : ¬ key x ≤ key y := by simpa [le] using earlier y List.mem_cons_self
      simp [best, h]

/-- Descending score, then ascending source ID, as in candidate_search.rs. -/
def priority (score : α → β) (source : α → ℕ) (x : α) : βᵒᵈ ×ₗ ℕ :=
  toLex (OrderDual.toDual (score x), source x)

theorem priority_le_iff (score : α → β) (source : α → ℕ) (a b : α) :
    priority score source a ≤ priority score source b ↔
      score b < score a ∨ score a = score b ∧ source a ≤ source b := by
  simp [priority, Prod.Lex.toLex_le_toLex]

theorem growth_choice (score : α → β) (source : α → ℕ) (xs : List α) :
    stream (priority score source) xs = (xs.mergeSort (fun a b =>
      decide (score b < score a ∨ score a = score b ∧ source a ≤ source b))).head? := by
  simpa only [priority_le_iff] using stream_eq_sorted_head (priority score source) xs

end Research.GrowthChoice
