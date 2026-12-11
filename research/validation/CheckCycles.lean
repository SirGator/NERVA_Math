import Research.Model.Discovery

/-! Specs for the next sequence experiment. Neither the operation library nor
the hidden word occurs here. The first statement assumes strict separation
for each row of an ideal additive readout. -/
namespace Research.Cycles

variable {Row Input A B Output : Type}

def deficit (gap : Row → Nat) (rows : List Row) : Nat := (rows.map gap).sum

theorem pooled_agreement (gap : Row → Nat) (rows : List Row) :
    deficit gap rows = 0 ↔ ∀ r ∈ rows, gap r = 0 := by
  induction rows with
  | nil => simp [deficit]
  | cons r rs ih =>
    simp only [List.forall_mem_cons, ← ih, deficit, List.map_cons, List.sum_cons]
    omega

-- A finite certificate only needs to cover reachable state pairs.
theorem transfer (left : A → Input → A) (right : B → Input → B)
    (viewA : A → Output) (viewB : B → Output) (related : A → B → Prop)
    (agree : ∀ a b, related a b → viewA a = viewB b)
    (closed : ∀ a b, related a b → ∀ i, related (left a i) (right b i))
    (a : A) (b : B) (initial : related a b) (xs : List Input) :
    viewA (xs.foldl left a) = viewB (xs.foldl right b) := by
  induction xs generalizing a b with
  | nil => exact agree a b initial
  | cons i xs ih => exact ih _ _ (closed a b initial i)

-- A disagreement on a single experiment refutes equivalence.
theorem counterexample (left right : List Input → Output) (w : List Input)
    (different : left w ≠ right w) :
    ¬ ∀ xs, left xs = right xs := fun h => different (h w)

end Research.Cycles
