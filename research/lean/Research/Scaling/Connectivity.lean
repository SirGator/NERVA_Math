import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Iterate

/-! # Welche Quellen erreichen eine einzelne Antwortzelle? -/

namespace Research.Scaling

variable {Node Value : Type} [DecidableEq Node]

/-- Vollständige Abhängigkeiten eines synchronen Schritts. Liest eine
Zelle ihren eigenen alten Zustand, zählt sie als eigener Vorgänger. -/
def LocalStep (parents : Node → Finset Node) (step : (Node → Value) → Node → Value) : Prop :=
  ∀ x y v, (∀ u ∈ parents v, x u = y u) → step x v = step y v

def cone (parents : Node → Finset Node) : ℕ → Node → Finset Node
  | 0, v => {v}
  | t+1, v => (parents v).biUnion (cone parents t)

variable {parents : Node → Finset Node} {step : (Node → Value) → Node → Value}

theorem cone_size {d : ℕ} (degree : ∀ v, (parents v).card ≤ d) (t : ℕ) (v : Node) :
    (cone parents t v).card ≤ d^t := by
  induction t generalizing v with
  | zero => simp [cone]
  | succ t ih =>
    rw [cone, pow_succ']
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => ih u)).trans
      (Nat.mul_le_mul_right _ (degree v))

theorem cone_agreement (rule : LocalStep parents step)
    (t : ℕ) (v : Node) (x y : Node → Value)
    (agree : ∀ u ∈ cone parents t v, x u = y u) :
    step^[t] x v = step^[t] y v := by
  induction t generalizing v with
  | zero => exact agree v (by simp [cone])
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply rule
    intro u hu
    exact ih u (fun w hw => agree w (Finset.mem_biUnion.mpr ⟨u, hu, hw⟩))

/-- Jede verlangte Quelle kann die Ausgabe allein umschalten. Unbeteiligte
Zellen außerhalb des Kegels erhöhen diese Grenze bei fester Tiefe nicht. -/
theorem necessary_sources (rule : LocalStep parents step) {d : ℕ}
    (degree : ∀ v, (parents v).card ≤ d) (t : ℕ) (v : Node) (sources : Finset Node)
    (essential : ∀ u ∈ sources, ∃ x y : Node → Value,
      (∀ j, j ≠ u → x j = y j) ∧ step^[t] x v ≠ step^[t] y v) :
    sources.card ≤ d^t := by
  suffices sources ⊆ cone parents t v from (Finset.card_le_card this).trans (cone_size degree t v)
  intro u hu
  obtain ⟨x, y, eq, diff⟩ := essential u hu
  by_contra absent
  exact diff (cone_agreement rule t v x y (fun j hj => eq j (by
    intro same
    exact absent (same ▸ hj))))

end Research.Scaling
