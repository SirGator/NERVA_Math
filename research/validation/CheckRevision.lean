import Research.Model.Discovery

/-! A specification for cumulative evidence, independent of the proposed
programs and world. This does not assume that floating point STDP has
unbounded dynamic range. The separation condition is local to one run. -/
namespace Research.Revision

variable {X Y H : Type} [DecidableEq Y]

def hits (p : X → Y) : List (X × Y) → Nat
  | [] => 0
  | (x, y) :: rest => (if p x = y then 1 else 0) + hits p rest

theorem hits_le (p : X → Y) (xs : List (X × Y)) : hits p xs ≤ xs.length := by
  induction xs with
  | nil => simp [hits]
  | cons xy xs ih =>
    rcases xy with ⟨x, y⟩
    simp only [hits, List.length_cons]
    split <;> omega

theorem full_iff (p : X → Y) (xs : List (X × Y)) :
    hits p xs = xs.length ↔ ∀ z ∈ xs, p z.1 = z.2 := by
  induction xs with
  | nil => simp [hits]
  | cons xy xs ih =>
    rcases xy with ⟨x, y⟩
    have := hits_le p xs
    simp only [hits, List.length_cons, List.forall_mem_cons, ← ih]
    by_cases h : p x = y
    · simp [h]
      omega
    · simp [h]
      omega

-- A spike at the separated threshold reads out precisely the programs
-- consistent with the whole history, including newly proposed programs.
theorem readout (p : X → Y) (xs : List (X × Y)) (level : Nat → Nat) (threshold : Nat)
    (below : ∀ i < xs.length, level i < threshold)
    (above : threshold ≤ level xs.length) :
    threshold ≤ level (hits p xs) ↔ ∀ z ∈ xs, p z.1 = z.2 := by
  rw [← full_iff]
  constructor
  · intro spike
    exact (hits_le p xs).eq_or_lt.resolve_right (fun h => (below _ h).not_ge spike)
  · intro he
    rwa [he]

-- If every previous candidate has been contradicted, a supported program
-- after expansion is necessarily new and respects the old evidence too.
theorem revision (eval : H → X → Y) (old fresh : List H) (xs : List (X × Y))
    (x : X) (y : Y)
    (failed : ∀ p ∈ old, hits (eval p) ((x,y) :: xs) < xs.length + 1)
    (h : H) (candidate : h ∈ old ++ fresh)
    (accepted : hits (eval h) ((x,y) :: xs) = xs.length + 1) :
    h ∈ fresh ∧ eval h x = y ∧ ∀ z ∈ xs, eval h z.1 = z.2 := by
  have hf := (full_iff (eval h) ((x,y) :: xs)).mp accepted
  exact ⟨(List.mem_append.mp candidate).resolve_left (fun hm => (failed _ hm).ne accepted),
    hf _ List.mem_cons_self, fun z hz => hf z (List.mem_cons_of_mem _ hz)⟩

end Research.Revision
