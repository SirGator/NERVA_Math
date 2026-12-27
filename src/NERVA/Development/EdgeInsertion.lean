import NERVA.Development.RelayPaths

/-!
# H104 · Inserting one directed edge on existing neuron IDs

An insertion may bridge two previously disconnected parts of the graph.
The paths count directed edges. Weights, delays and activity are outside
this structural model.
-/

namespace NERVA.Development.EdgeInsertion

open RelayPaths Relation

variable {N : Type} {E F : Edges N} {i o u v x : N} {k a b : ℕ}

/-- Keep every old edge and add the ordered pair (u,v). -/
def insertEdge (E : Edges N) (u v s t : N) : Prop := E s t ∨ (s = u ∧ t = v)

private theorem append_old (p : Within (insertEdge E u v) i a x) (q : Within E x b o) :
    Within (insertEdge E u v) i (a+b) o := by
  induction q with
  | start => exact p
  | pad _ ih => exact ih.pad
  | step _ edge ih => exact ih.step (.inl edge)

private theorem keep (p : Within E i k o) : Within (insertEdge E u v) i k o := by
  simpa only [Nat.zero_add] using append_old (u := u) (v := v) .start p

private theorem stay (x : N) (n : ℕ) : Within E x n x := by
  induction n with
  | zero => exact .start
  | succ _ ih => exact ih.pad

/-- Exact test for an upper bound on the number of hops. The prefix and
suffix use old edges only. Repeated traversals of the new edge can be
reduced to one by dropping the intervening loop and padding the budget. -/
theorem within_iff :
    Within (insertEdge E u v) i k o ↔
      Within E i k o ∨ ∃ a b, a + 1 + b = k ∧ Within E i a u ∧ Within E v b o := by
  constructor
  · intro path
    induction path with
    | start => exact .inl .start
    | pad _ ih =>
      rcases ih with old | ⟨a, b, rfl, p, q⟩
      · exact .inl old.pad
      · exact .inr ⟨a, b+1, rfl, p, q.pad⟩
    | step _ edge ih =>
      rcases edge with edge | ⟨rfl, rfl⟩
      · rcases ih with old | ⟨a, b, rfl, p, q⟩
        · exact .inl (old.step edge)
        · exact .inr ⟨a, b+1, rfl, p, q.step edge⟩
      · rcases ih with old | ⟨a, b, rfl, p, _⟩
        · exact .inr ⟨_, 0, rfl, old, .start⟩
        · exact .inr ⟨a, b+1, rfl, p, stay _ _⟩
  · rintro (old | ⟨a, b, rfl, p, q⟩)
    · exact keep old
    · exact append_old ((keep p).step (.inr ⟨rfl, rfl⟩)) q

/-- For a previously unreachable pair, the old paths to the source and from
the target of the inserted edge are jointly necessary and sufficient. -/
theorem new_connection_iff (gap : ¬ ReflTransGen E i o) :
    ReflTransGen (insertEdge E u v) i o ↔ ReflTransGen E i u ∧ ReflTransGen E v o := by
  simp only [reachable_iff] at gap ⊢
  constructor
  · rintro ⟨n, path⟩
    rcases within_iff.mp path with old | ⟨a, b, _, p, q⟩
    · exact (gap ⟨n, old⟩).elim
    · exact ⟨⟨a, p⟩, ⟨b, q⟩⟩
  · rintro ⟨⟨a, p⟩, ⟨b, q⟩⟩
    exact ⟨a+1+b, within_iff.mpr (.inr ⟨a, b, rfl, p, q⟩)⟩

/-- Every subgraph witnessing the new connection must contain u → v, which
was absent before. This necessity still holds with simultaneous pruning. -/
theorem edge_required (gap : ¬ ReflTransGen E i o) (sub : F ≤ insertEdge E u v)
    (connected : ReflTransGen F i o) : F u v ∧ ¬ E u v := by
  have required : ¬ (F u v → E u v) := by
    intro replace
    have old : F ≤ E := by
      intro s t e
      rcases sub s t e with kept | ⟨rfl, rfl⟩
      · exact kept
      · exact replace e
    exact gap (ReflTransGen.mono old i o connected)
  exact not_imp.mp required

end NERVA.Development.EdgeInsertion
