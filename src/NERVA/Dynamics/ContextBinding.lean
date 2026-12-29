module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Function.Defs

/-!
# What two labels and a later query can identify

Two distinct names occur in the same fixed order. Only their binary labels
and the subsequent query vary. Observations may be arbitrary strings,
including malformed answers. The state before the query must retain both
labels if either query is to be answered in all four contexts.
-/
@[expose] public section

namespace NERVA.Dynamics.ContextBinding

variable {Y Z : Type*} [DecidableEq Y]

def hit (x y : Y) : ℕ := if x = y then 1 else 0

theorem hit_le (x y : Y) : hit x y ≤ 1 := by
  unfold hit
  split <;> decide

/-- Two equally weighted worlds, same observation, distinct correct outputs. -/
theorem hidden (a b y : Y) (ne : a ≠ b) : hit y a + hit y b ≤ 1 := by
  by_cases e : y = a
  · subst y
    simp [hit, ne]
  · simpa [hit, e] using hit_le y b

/-- No assumption about which outputs, if any, are valid labels. -/
def score (a b : Y) (p q : Bool → Bool → Y) : ℕ :=
  hit (p false false) a + hit (q false false) a +
  hit (p false true) a + hit (q false true) b +
  hit (p true false) b + hit (q true false) a +
  hit (p true true) b + hit (q true true) b

/-- A missing first label forces at least two mistakes. -/
theorem ignores_first (a b : Y) (ne : a ≠ b) (p q : Bool → Bool → Y)
    (miss : ∀ j, p false j = p true j) : score a b p q ≤ 6 := by
  unfold score
  rw [miss false, miss true]
  have h₀ := hidden a b (p true false) ne
  have h₁ := hidden a b (p true true) ne
  have h₂ := hit_le (q false false) a
  have h₃ := hit_le (q false true) b
  have h₄ := hit_le (q true false) a
  have h₅ := hit_le (q true true) b
  omega

theorem ignores_second (a b : Y) (ne : a ≠ b) (p q : Bool → Bool → Y)
    (miss : ∀ i, q i false = q i true) : score a b p q ≤ 6 := by
  unfold score
  rw [miss false, miss true]
  have h₀ := hidden a b (q false true) ne
  have h₁ := hidden a b (q true true) ne
  have h₂ := hit_le (p false false) a
  have h₃ := hit_le (p false true) a
  have h₄ := hit_le (p true false) b
  have h₅ := hit_le (p true true) b
  omega

/-- A query-independent output can be right twice if labels agree,
and at most once if they differ. -/
theorem ignores_query (a b : Y) (ne : a ≠ b) (p : Bool → Bool → Y) :
    score a b p p ≤ 6 := by
  unfold score
  have h₀ := hidden a b (p false true) ne
  have h₁ := hidden a b (p true false) ne
  have h₂ := hit_le (p false false) a
  have h₃ := hit_le (p true true) b
  omega

theorem last_label_attains (a b : Y) (ne : a ≠ b) :
    score a b (fun _ j => if j then b else a) (fun _ j => if j then b else a) = 6 := by
  simp [score, hit, ne, Ne.symm ne]

omit [DecidableEq Y] in
/-- Queries may be arbitrarily long deterministic evolutions from state z.
There is no need to identify the internal representation of a name. -/
theorem distinct_histories {L : Type*} (encode : L → Y)
    (inj : Function.Injective encode) (state : L × L → Z)
    (first second : Z → Y)
    (left : ∀ x, first (state x) = encode x.1)
    (right : ∀ x, second (state x) = encode x.2) :
    Function.Injective state := by
  intro u v eq
  apply Prod.ext
  · exact inj ((left u).symm.trans ((congrArg first eq).trans (left v)))
  · exact inj ((right u).symm.trans ((congrArg second eq).trans (right v)))

/-- An injective history code alone does not force the output to use it. -/
example : Function.Injective (fun x : Bool × Bool => x) ∧
    score false true (fun _ j => j) (fun _ j => j) = 6 := by
  exact ⟨fun _ _ h => h, by decide⟩

end NERVA.Dynamics.ContextBinding
