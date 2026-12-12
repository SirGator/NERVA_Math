import Research.Model.FrozenGraph

/-! All frozen readouts are checked, including the alternatives that the
finite experiments could not distinguish. The independent specification
uses arbitrary finite paths, with no bound on path length. -/
namespace Research.GraphAudit
open FrozenGraph FiniteLoop Relation

variable {α : Type}

def edge (e : Links α) (x y : α) := (x, y) ∈ e
def paths (e : Links α) : Links α := {p | TransGen (edge e) p.1 p.2}

theorem first (e : Links α) : e ⊆ paths e :=
  fun _ h => TransGen.single h

theorem sound {a b e : Links α} (ha : a ⊆ paths e) (hb : b ⊆ paths e) :
    clause0 a b ⊆ paths e := by
  rintro ⟨x, y⟩ ⟨m, h₁, h₂⟩
  exact TransGen.trans (r := edge e) (a := x) (b := m) (c := y) (ha h₁) (hb h₂)

variable [Finite α]

-- Besides preserving the invariant, a step must be able to append
-- one edge. The finite-loop result then supplies completeness.
theorem append (e : Links α) (f : Links α → Links α)
    (safe : ∀ s ⊆ paths e, f s ⊆ paths e)
    (next : ∀ s, e ⊆ s → clause0 s e ⊆ f s) : settle f e = paths e := by
  have base : e ⊆ settle f e := includes f e _
  refine Set.Subset.antisymm (invariant f e (first e) safe _) ?_
  rintro ⟨x, y⟩ h
  change TransGen (edge e) x y at h
  induction h with
  | single h => exact base h
  | tail _ h ih => exact closed f e (next _ base ⟨_, ih, h⟩)

theorem task0 (e : Links α) : task0_0 e = paths e := by
  apply append
  · exact fun _ h => sound h h
  · rintro s hs ⟨x,y⟩ ⟨m, hx, hy⟩
    exact ⟨m, hx, hs hy⟩

theorem task0_alt1 (e : Links α) : task0_1 e = paths e := by
  apply append
  · exact fun _ h => sound h (first e)
  · exact fun _ _ => Set.Subset.rfl

-- The third candidate extends on the other side. Use induction on
-- the first edge, allowing self-loops and repeated vertices.
theorem task0_alt2 (e : Links α) : task0_2 e = paths e := by
  let f := fun s => clause0 e s
  change settle f e = _
  have base : e ⊆ settle f e := includes f e _
  refine Set.Subset.antisymm
    (invariant f e (first e) (fun _ h => sound (first e) h) _) ?_
  rintro ⟨x, y⟩ h
  change TransGen (edge e) x y at h
  induction h using TransGen.head_induction_on with
  | single h => exact base h
  | head h _ ih => exact closed f e ⟨_, h, ih⟩

theorem prerequisites (e : Links α) (l r : Set α) (v : α) :
    v ∈ task1_0 e l r ↔ ∃ x ∈ l, ReflTransGen (edge e) x v := by
  rw [task1_0, task0]
  constructor
  · rintro (h | ⟨x, hx, hp⟩)
    · exact ⟨v, h, ReflTransGen.refl⟩
    · exact ⟨x, hx, TransGen.to_reflTransGen hp⟩
  · rintro ⟨x, hx, hp⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hp with rfl | h
    · exact Or.inl hx
    · exact Or.inr ⟨x, hx, h⟩

theorem affected (e : Links α) (l r : Set α) (v : α) :
    v ∈ task2_0 e l r ↔ ∃ y ∈ r, ReflTransGen (edge e) v y := by
  rw [task2_0, task0]
  constructor
  · rintro (h | ⟨y, hy, hp⟩)
    · exact ⟨v, h, ReflTransGen.refl⟩
    · exact ⟨y, hy, TransGen.to_reflTransGen hp⟩
  · rintro ⟨y, hy, hp⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hp with rfl | h
    · exact Or.inl hy
    · exact Or.inr ⟨y, hy, h⟩

-- A module must lie on a walk from a requested target to an edit.
-- Either end may be the module itself, even in a cyclic import graph.
theorem repair (e : Links α) (l r : Set α) (v : α) :
    v ∈ task3_0 e l r ↔ ∃ x ∈ l, ∃ y ∈ r,
      ReflTransGen (edge e) x v ∧ ReflTransGen (edge e) v y := by
  rw [task3_0, Set.mem_inter_iff, prerequisites, affected]
  exact ⟨fun ⟨⟨x, hx, h⟩, ⟨y, hy, k⟩⟩ => ⟨x, hx, y, hy, h, k⟩,
         fun ⟨x, hx, y, hy, h, k⟩ => ⟨⟨x, hx, h⟩, ⟨y, hy, k⟩⟩⟩

theorem alternatives (e : Links α) (l r : Set α) :
    task0_0 e = task0_1 e ∧ task0_0 e = task0_2 e ∧
    task1_0 e l r = task1_1 e l r ∧ task2_0 e l r = task2_1 e l r ∧
    task3_0 e l r = task3_1 e l r := by
  rw [task0, task0_alt1, task0_alt2]
  exact ⟨rfl, rfl, Set.union_comm _ _, Set.union_comm _ _, Set.inter_comm _ _⟩

end Research.GraphAudit
