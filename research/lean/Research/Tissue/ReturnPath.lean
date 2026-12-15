module

public import Mathlib

@[expose] public section

/-! LR-0072. Directed access to the original tissue after appending cells.
Edges are potential routes for signals. Resource competition can also
couple cells without any such route. -/
namespace Research.Tissue.ReturnPath

variable {V : Type*} (edge : V → V → Prop) (old : Set V)

def reaches (x : V) := ∃ y ∈ old, Relation.ReflTransGen edge x y

def exits (s : Set V) := ∃ x ∈ s, ∃ y ∉ s, edge x y

/-- An incoming contact from the old tissue is insufficient for a return. -/
theorem stays_inside {s : Set V} (closed : ¬ exits edge s) {x y : V}
    (start : x ∈ s) (path : Relation.ReflTransGen edge x y) : y ∈ s := by
  induction path with
  | refl => exact start
  | tail _ step ih =>
    by_contra outside
    exact closed ⟨_, ih, _, outside, step⟩

/-- One escaping edge for the entire extension is too weak. Every
nonempty subset disjoint from the original tissue must have an exit. -/
theorem return_iff :
    (∀ x, reaches edge old x) ↔
      ∀ s : Set V, s.Nonempty → Disjoint s old → exits edge s := by
  constructor
  · intro all s ne disj
    obtain ⟨x, hx⟩ := ne
    obtain ⟨y, hy, path⟩ := all x
    by_contra closed
    exact Set.disjoint_left.mp disj (stays_inside edge closed hx path) hy
  · intro escape x
    by_contra hx
    let trapped := {v | ¬ reaches edge old v}
    have disj : Disjoint trapped old := by
      apply Set.disjoint_left.mpr
      exact fun v hv ho => hv ⟨v, ho, .refl⟩
    obtain ⟨i, hi, j, hj, step⟩ := escape trapped ⟨x, hx⟩ disj
    have r : reaches edge old j := by
      by_contra h
      exact hj h
    obtain ⟨k, hk, path⟩ := r
    exact hi ⟨k, hk, path.head step⟩

theorem no_return {x : V} (fresh : x ∉ old)
    (absent : ∀ a b, a ∉ old → b ∈ old → ¬ edge a b) : ¬ reaches edge old x := by
  have closed : ¬ exits edge oldᶜ := by
    rintro ⟨i, hi, j, hj, e⟩
    exact absent i j hi (by simpa using hj) e
  rintro ⟨y, hy, path⟩
  exact stays_inside edge closed (show x ∈ oldᶜ from fresh) path hy

/-- Giving every new cell a direct return is sufficient, but not necessary. -/
theorem direct_sufficient
    (direct : ∀ a, a ∉ old → ∃ b ∈ old, edge a b) : ∀ x, reaches edge old x := by
  intro x
  by_cases h : x ∈ old
  · exact ⟨x, h, .refl⟩
  obtain ⟨y, hy, e⟩ := direct x h
  exact ⟨y, hy, .single e⟩

theorem indirect_example :
    (∀ x : ℕ, reaches (fun i j => i = j + 1) {0} x) ∧
    ¬ (∃ j ∈ ({0} : Set ℕ), 2 = j + 1) := by
  constructor
  · intro x
    induction x with
    | zero => exact ⟨0, rfl, .refl⟩
    | succ x ih =>
      obtain ⟨k, hk, path⟩ := ih
      exact ⟨k, hk, path.head rfl⟩
  · simp

/-- Even without an outgoing contact, a newly admitted competitor can
consume the last growth unit and thereby alter the old population. -/
theorem budget_coupling :
    let grantOld := fun (earlier : ℕ) => min 1 (1 - earlier)
    grantOld 0 ≠ grantOld 1 := by decide

end Research.Tissue.ReturnPath
