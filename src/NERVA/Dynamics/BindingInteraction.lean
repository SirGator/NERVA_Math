module

public import NERVA.Dynamics.ContextBinding
public import NERVA.Dynamics.CellSelectivity

/-!
# Response interactions in a two-name binding experiment

Rows are histories assigning values (1,2) and (2,1) to the same two
names. Columns are queries about the first and second names. Let each
entry be output logit 1 minus output logit 2. Positive diagonal and
negative off-diagonal entries are required for unique correct winners.
No assumption is made about how the dynamical system produced the logits.
-/
@[expose] public section

namespace NERVA.Dynamics.ContextBinding

noncomputable section

/-- History-by-query interaction, with row-major arguments. -/
def interaction (a b c d : ℝ) : ℝ := (a-b) - (c-d)

/-- The four scores are sums of a history term and a query term. -/
def additive (a b c d : ℝ) : Prop :=
  ∃ x y u v : ℝ, a = x+u ∧ b = x+v ∧ c = y+u ∧ d = y+v

theorem additive_iff {a b c d : ℝ} :
    additive a b c d ↔ interaction a b c d = 0 := by
  unfold interaction
  constructor
  · rintro ⟨x, y, u, v, rfl, rfl, rfl, rfl⟩
    ring
  · intro h
    exact ⟨a, c, 0, b-a, by ring, by ring, by ring, by linarith⟩

/-- Every m-separated conflict reversal has interaction at least 4m. -/
theorem margin {a b c d m : ℝ} (ha : m ≤ a) (hb : b ≤ -m)
    (hc : c ≤ -m) (hd : m ≤ d) : 4*m ≤ interaction a b c d := by
  unfold interaction
  linarith

theorem separated {a b c d : ℝ} (ha : 0 < a) (hb : b < 0)
    (hc : c < 0) (hd : 0 < d) : CellSelectivity.separates a b c d := by
  exact Or.inr ((max_lt hb hc).trans (lt_min ha hd))

/-- Even allowing ties in favour of label 2, addition is insufficient. -/
theorem reversal {a b c d : ℝ} (ha : 0 < a) (hb : b ≤ 0)
    (hc : c ≤ 0) (hd : 0 < d) : ¬ additive a b c d := by
  rw [additive_iff]
  unfold interaction
  linarith

/-- The measured interaction survives small changes in all four logit
differences. The bound is on the signed difference per entry. -/
theorem perturbation {a b c d x y z w ε : ℝ}
    (ha : |x-a| ≤ ε) (hb : |y-b| ≤ ε) (hc : |z-c| ≤ ε) (hd : |w-d| ≤ ε) :
    |interaction x y z w - interaction a b c d| ≤ 4*ε := by
  rw [abs_le] at *
  unfold interaction
  constructor <;> linarith

/-- Interaction can be arbitrarily large despite a constant choice. -/
theorem insufficient (k : ℝ) (hk : 0 < k) :
    ∃ a b c d, k < interaction a b c d ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  refine ⟨k+1, 1, 1, k+1, ?_, ?_, ?_, ?_, ?_⟩
  · unfold interaction
    linarith
  all_goals linarith

end

end NERVA.Dynamics.ContextBinding
