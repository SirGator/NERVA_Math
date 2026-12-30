module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Directional constraints for local wiring experiments

Counts use the source as the first argument. The population being
partitioned can be just the interior of a region. Edges to the rest of
the circuit then do not enter either degree.
-/

namespace NERVA.Token.TissueBalance

variable {V : Type*} [DecidableEq V]

/-- Number of contacts from a set of sources to a set of targets. -/
def contacts (edges : V → V → ℕ) (sources targets : Finset V) : ℕ :=
  ∑ x ∈ sources, ∑ y ∈ targets, edges x y

theorem split_targets (edges : V → V → ℕ) (sources : Finset V)
    {inside whole : Finset V} (sub : inside ⊆ whole) :
    contacts edges sources (whole \ inside) + contacts edges sources inside =
      contacts edges sources whole := by
  unfold contacts
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_sdiff sub

theorem split_sources (edges : V → V → ℕ) (targets : Finset V)
    {inside whole : Finset V} (sub : inside ⊆ whole) :
    contacts edges (whole \ inside) targets + contacts edges inside targets =
      contacts edges whole targets :=
  Finset.sum_sdiff sub

/-- Outgoing and incoming counts of a cut have the same imbalance as
the summed outdegrees and indegrees on its inner side. -/
theorem boundary (edges : V → V → ℕ) {inside whole : Finset V}
    (sub : inside ⊆ whole) :
    contacts edges inside (whole \ inside) + contacts edges whole inside =
      contacts edges (whole \ inside) inside + contacts edges inside whole := by
  have a := split_targets edges inside sub
  have b := split_sources edges inside sub
  omega

/-- Matching the two degrees of each cell forces equal counts across
every cut. Degrees of different cells may differ. -/
theorem balanced (edges : V → V → ℕ) {inside whole : Finset V}
    (sub : inside ⊆ whole)
    (degree : ∀ x ∈ inside, (∑ y ∈ whole, edges x y) = ∑ y ∈ whole, edges y x) :
    contacts edges inside (whole \ inside) = contacts edges (whole \ inside) inside := by
  have totals : contacts edges inside whole = contacts edges whole inside := by
    unfold contacts
    rw [Finset.sum_congr (s₁ := inside) rfl degree, Finset.sum_comm]
  have h := boundary edges sub
  rw [totals] at h
  exact Nat.add_right_cancel h

omit [DecidableEq V] in
theorem empty_iff (edges : V → V → ℕ) (sources targets : Finset V) :
    contacts edges sources targets = 0 ↔
      ∀ x ∈ sources, ∀ y ∈ targets, edges x y = 0 := by
  unfold contacts
  simp only [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _]

/-- Every contact has an internal return path. Take the set of cells
reachable from the target. No contact leaves it. By balance no contact
enters it either, so it already contains the source. -/
theorem return_path (edges : V → V → ℕ) (whole : Finset V)
    (degree : ∀ x ∈ whole, (∑ y ∈ whole, edges x y) = ∑ y ∈ whole, edges y x)
    {x y : V} (hx : x ∈ whole) (hy : y ∈ whole) (edge : 0 < edges x y) :
    Relation.ReflTransGen (fun u v => u ∈ whole ∧ v ∈ whole ∧ 0 < edges u v) y x := by
  classical
  let step := fun u v => u ∈ whole ∧ v ∈ whole ∧ 0 < edges u v
  let seen := whole.filter (Relation.ReflTransGen step y)
  have sub : seen ⊆ whole := Finset.filter_subset _ _
  have closed : contacts edges seen (whole \ seen) = 0 := by
    apply (empty_iff ..).mpr
    intro u hu v hv
    obtain ⟨inV, unseen⟩ := Finset.mem_sdiff.mp hv
    apply Nat.eq_zero_of_not_pos
    intro positive
    exact unseen (Finset.mem_filter.mpr
      ⟨inV, ((Finset.mem_filter.mp hu).2).tail ⟨sub hu, inV, positive⟩⟩)
  rw [balanced edges sub (fun u hu => degree u (sub hu))] at closed
  have reach : y ∈ seen := Finset.mem_filter.mpr ⟨hy, .refl⟩
  by_contra missing
  have outside : x ∈ whole \ seen :=
    Finset.mem_sdiff.mpr ⟨hx, fun h => missing (Finset.mem_filter.mp h).2⟩
  exact (Nat.ne_of_gt edge) ((empty_iff ..).mp closed x outside y reach)

/-- Matching both degree lists across two constructions preserves the
imbalance even when individual outdegrees and indegrees are different. -/
theorem matched (a b : V → V → ℕ) {inside whole : Finset V}
    (sub : inside ⊆ whole)
    (outgoing : ∀ x ∈ inside, (∑ y ∈ whole, a x y) = ∑ y ∈ whole, b x y)
    (incoming : ∀ y ∈ inside, (∑ x ∈ whole, a x y) = ∑ x ∈ whole, b x y) :
    contacts a inside (whole \ inside) + contacts b (whole \ inside) inside =
      contacts b inside (whole \ inside) + contacts a (whole \ inside) inside := by
  have out : contacts a inside whole = contacts b inside whole :=
    Finset.sum_congr rfl outgoing
  have into : contacts a whole inside = contacts b whole inside := by
    unfold contacts
    rw [Finset.sum_comm, Finset.sum_comm (s := whole)]
    exact Finset.sum_congr rfl incoming
  have ha := boundary a sub
  have hb := boundary b sub
  omega

/-- Quotas are indexed by target field, then source field. -/
inductive Form
  | distributed | layers | groups | stages
  deriving DecidableEq

def quota (form : Form) (target source : Fin 6) : ℕ :=
  let i := target.val
  let j := source.val
  match form with
  | .distributed => 2
  | .layers =>
    if i = j then (if i = 0 ∨ i = 5 then 8 else 4)
    else if i + 1 = j ∨ j + 1 = i then 4 else 0
  | .groups => if i = j then 9 else if (j + 1) % 6 = i then 3 else 0
  | .stages => if i / 2 = j / 2 then 2 else if (j / 2 + 1) % 3 = i / 2 then 4 else 0

def six (f : Fin 6 → ℕ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

/-- Row and column budgets, and enough distinct partners per field
for six fields of twenty cells with no self-contact. -/
theorem examples (form : Form) :
    ∀ i : Fin 6, six (quota form i) = 12 ∧ six (fun j => quota form j i) = 12 ∧
      ∀ j : Fin 6, quota form i j ≤ (if i = j then 19 else 20) := by
  cases form <;> decide

/-- Counts internal to fields 0–2, then outgoing and incoming. Each
target receives its field quota and there are twenty targets per field. -/
def half (form : Form) :=
  let first := fun f : Fin 6 → ℕ => f 0 + f 1 + f 2
  let last := fun f : Fin 6 → ℕ => f 3 + f 4 + f 5
  (20 * first (fun i => first (quota form i)),
   20 * last (fun i => first (quota form i)),
   20 * first (fun i => last (quota form i)))

theorem half_table :
    [half .distributed, half .layers, half .groups, half .stages] =
      [(360, 360, 360), (640, 80, 80), (660, 60, 60), (360, 360, 360)] := by
  decide

end NERVA.Token.TissueBalance
