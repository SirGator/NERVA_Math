module

public import Mathlib
public import Research.Scaling.Foundations

@[expose] public section

/-! LR-0074 · NSCRD. Minimality over a design family does not require monotone success. -/
namespace Research.Scaling.Feasibility

open Foundations

def sizes (family : Set Outcome) (limit : Outcome) : Set ℕ :=
  {n | ∃ x ∈ family, accepts limit x ∧ x.cost.cells = n}

theorem minimum_iff (S : Set ℕ) : (∃ n, IsLeast S n) ↔ S.Nonempty := by
  classical
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,h.1⟩
  · intro h
    have e : ∃ n, n ∈ S := h
    exact ⟨Nat.find e, Nat.find_spec e, fun _ k => Nat.find_min' e k⟩

theorem empty_no_minimum : ¬ ∃ n, IsLeast (∅ : Set ℕ) n := by
  rw [minimum_iff]
  simp

theorem restrict_family (D : Set Outcome) {a b : Outcome} (h : accepts b a) :
    sizes D a ⊆ sizes D b := by
  rintro _ ⟨x,hx,p,e⟩
  exact ⟨x,hx,tighter h p,e⟩

theorem minimum_order {D : Set Outcome} {a b : Outcome} {k m : ℕ}
    (h : accepts b a) (ha : IsLeast (sizes D a) k) (hb : IsLeast (sizes D b) m) : m ≤ k :=
  hb.2 (restrict_family D h ha.1)

def frontier (s : Set Cost) : Set Cost := {x ∈ s | ∀ y ∈ s, ¬ dominates y x}

theorem frontier_exists {s : Set Cost} (finite : s.Finite) (ne : s.Nonempty) :
    (frontier s).Nonempty := by
  -- The potential only proves termination. It never ranks the frontier.
  obtain ⟨x,hx,minimal⟩ := Set.exists_min_image s
    (fun c => c.cells + c.contacts + c.bytes + c.wallUs) finite ne
  refine ⟨x,hx,?_⟩
  rintro y hy ⟨le,strict⟩
  have := minimal y hy
  unfold within at le strict
  omega

end Research.Scaling.Feasibility
