module
public import Mathlib.Data.Finset.Card
public section

/-! What a passive measurement can justify. No assumptions on the learning rule. -/
namespace Research.Observation

variable {S I D E : Type}

-- Observers have no route into the next input or model state. This claim
-- concerns identical inputs, not wall-clock timing of a live external guest.
def watch (step : S → I → S) (report : D → S → D) (state : S × D) (x : I) :=
  let next := step state.1 x
  (next, report state.2 next)

theorem passive (step : S → I → S) (report : D → S → D) (s : S) (d : D) (xs : List I) :
    (xs.foldl (watch step report) (s, d)).1 = xs.foldl step s := by
  induction xs generalizing s d with
  | nil => rfl
  | cons x xs ih => exact ih _ _

-- A complete input journal is a lossless checkpoint for a deterministic
-- transition with a known initial state, including hidden state and RNG.
theorem resume (step : S → I → S) (s : S) (history future : List I) :
    future.foldl step (history.foldl step s) = (history ++ future).foldl step s :=
  List.foldl_append.symm

-- Exact aggregation over disjoint regions. Counting inhibition again as a
-- fourth disjoint region would violate this partition.
theorem partition (inside : E → Bool) (xs : List E) :
    xs.countP inside + xs.countP (fun e => !(inside e)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases _ : inside e <;> simp <;> omega

theorem consecutive (select : E → Bool) (a b : List E) :
    (a ++ b).countP select = a.countP select + b.countP select :=
  List.countP_append

-- Within one fixed bin width, equal bins imply bounded jitter.
theorem synchrony (t u width : Nat) (positive : 0 < width)
    (same : t / width = u / width) : t < u + width ∧ u < t + width := by
  have ht := Nat.mod_add_div t width
  rw [same] at ht
  have hu := Nat.mod_add_div u width
  have := Nat.mod_lt t positive
  have := Nat.mod_lt u positive
  omega

theorem boundary : (9 : Nat) + 1 = 10 ∧ 9 / 10 ≠ (10 : Nat) / 10 := by decide

-- A region change under an isolated intervention is an effect for this
-- context. Equal time series alone cannot identify such a dependency.
def depends (y : Bool → Bool → Bool) := ∃ x, y x true ≠ y x false

theorem confounding :
    (∀ x : Bool, (fun _ z => z) x x = (fun z _ => z) x x) ∧
    depends (fun _ z => z) ∧ ¬depends (fun z _ => z) := by
  exact ⟨fun _ => rfl, ⟨true, by decide⟩, fun ⟨_, h⟩ => h rfl⟩

-- A directed event witnesses an open route at emission. Pruning between
-- emission and arrival prevents a conclusion about the current adjacency.
theorem transmission {Node : Type} (present sent : Nat → Node → Node → Prop)
    (gate : ∀ t a b, sent t a b → present t a b) {a b : Node}
    (arrival : ∃ t, sent t a b) : ∃ t, present t a b := by
  obtain ⟨t, h⟩ := arrival
  exact ⟨t, gate t a b h⟩

theorem silent : ∃ (present sent : Bool → Bool → Prop),
    (∀ a b, sent a b → present a b) ∧ present true false ∧ ¬sent true false :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ _ _ => trivial, trivial, id⟩

end Research.Observation
