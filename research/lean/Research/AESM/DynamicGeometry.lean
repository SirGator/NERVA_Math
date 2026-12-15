module

public import Mathlib

@[expose] public section

/-! LR-0077. A directed multigraph is a time-indexed family of states.
Cell and contact IDs are permanent names, independent of coordinates.
Only the values at live IDs are used. -/
namespace Research.AESM.DynamicGeometry

abbrev Point := EuclideanSpace ℝ (Fin 3)

structure Graph where
  cells : Finset ℕ
  links : Finset ℕ
  position : ℕ → Point
  weight : ℕ → ℝ
  delay : ℕ → ℕ
  src : ℕ → ℕ
  dst : ℕ → ℕ

def Valid (g : Graph) := ∀ e ∈ g.links,
  g.src e ∈ g.cells ∧ g.dst e ∈ g.cells ∧ 0 < g.delay e

noncomputable def length (g : Graph) (e : ℕ) :=
  dist (g.position (g.src e)) (g.position (g.dst e))

theorem displacement (p q : ℕ → Point) (u v : ℕ) :
    |dist (q u) (q v) - dist (p u) (p v)| ≤ dist (q u) (p u) + dist (q v) (p v) := by
  have h := dist_triangle4 (q u) (p u) (p v) (q v)
  have k := dist_triangle4 (p u) (q u) (q v) (p v)
  rw [dist_comm (p v) (q v)] at h
  rw [dist_comm (p u) (q u)] at k
  rw [abs_le]
  constructor <;> linarith

theorem retained_radius (g : Graph) (p : ℕ → Point) (e : ℕ)
    (r δ : ℝ) (left : dist (p (g.src e)) (g.position (g.src e)) ≤ δ)
    (right : dist (p (g.dst e)) (g.position (g.dst e)) ≤ δ)
    (margin : length g e + 2*δ ≤ r) : length {g with position := p} e ≤ r := by
  have h := (le_abs_self _).trans (displacement g.position p (g.src e) (g.dst e))
  unfold length at *
  dsimp only
  linarith

theorem displaced_not_deleted (g : Graph) (p : ℕ → Point) :
    Valid {g with position := p} ↔ Valid g := Iff.rfl

theorem endpoints_live (g : Graph) (ok : Valid g) {v : ℕ} (gone : v ∉ g.cells) :
    ∀ e ∈ g.links, g.src e ≠ v ∧ g.dst e ≠ v := by
  intro e he
  obtain ⟨a,b,_⟩ := ok e he
  exact ⟨fun h => gone (h ▸ a), fun h => gone (h ▸ b)⟩

end Research.AESM.DynamicGeometry
