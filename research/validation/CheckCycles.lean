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

open Research.Discovery

variable {H State Time : Type}

-- All remaining programs predict the same state just before a probe.
-- Updating only the final position then eliminates exactly the same
-- hypotheses as checking the complete prefix from the beginning.
theorem one_position [DecidableEq State] (hs : Finset H)
    (step : H → Time → State → Input → State)
    (prior : H → State) (t : Time) (s : State)
    (common : ∀ h ∈ hs, prior h = s) (x : Input) (observed : State) :
    refine hs (fun h => step h t (prior h)) x observed =
    refine hs (fun h => step h t s) x observed := by
  ext h
  simp only [refine, Finset.mem_filter]
  exact and_congr_right (fun m => by rw [common h m])

theorem progress [DecidableEq State] (hs : Finset H)
    (predict : H → Input → State) (x : Input)
    (a b truth : H) (ha : a ∈ hs) (hb : b ∈ hs) (ht : truth ∈ hs)
    (split : predict a x ≠ predict b x) :
    let remaining := refine hs predict x (predict truth x)
    truth ∈ remaining ∧ remaining.card < hs.card := by
  exact ⟨preserves hs predict (predict truth) truth ht (fun _ => rfl) x,
    shrinks hs predict x _ a b ha hb split⟩

-- The clock can be the time residue modulo the lcm of all live periods.
-- If every transition agrees on a closed reachable set, any representative
-- can replace any other, including the hidden program if it is still live.
theorem consensus (hs : Finset H) (tick : Time → Time)
    (step : H → Time → State → Input → State)
    (reachable : Time → State → Prop)
    (closed : ∀ t s, reachable t s → ∀ h ∈ hs, ∀ x, reachable (tick t) (step h t s x))
    (unique : ∀ t s, reachable t s → ∀ h ∈ hs, ∀ k ∈ hs,
      ∀ x, step h t s x = step k t s x)
    (h k : H) (hh : h ∈ hs) (hk : k ∈ hs)
    (start : Time × State) (initial : reachable start.1 start.2) (xs : List Input) :
    xs.foldl (fun u x => (tick u.1, step h u.1 u.2 x)) start =
    xs.foldl (fun u x => (tick u.1, step k u.1 u.2 x)) start := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, unique _ _ initial h hh k hk x]
    exact ih _ (closed _ _ initial k hk x)

end Research.Cycles
