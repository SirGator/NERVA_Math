module

public import NERVA.Dynamics.OrderSpacing

/-!
# An existing continuous cell can separate pulse order

`OrderSpacing` treated arbitrary observations of two receptors. Here the
observer is one continuous neuron with two fixed signed afferents over the
three test slots. Each input must have a consistent temporal orientation.
We distinguish a sufficient circuit from the presence of that circuit in a
trained graph. Nothing about its acquisition is assumed.
-/

@[expose] public section
namespace NERVA.Dynamics.OrderCell

open OrderSpacing CellUpdate Real
noncomputable section

/-- After multiplication by g, an earlier pulse is more positive.
The two neighbouring differences include the required current margin. -/
def Ranked (x : Responses ℝ) (g δ : ℝ) : Prop :=
  δ ≤ g * (x.early - x.middle) ∧ δ ≤ g * (x.middle - x.late)

def drive (g h a b : ℝ) := g*a + h*b

/-- One decision threshold must work across all possible positions of
the unused slot. Scores for x before y must be strictly higher. -/
def Selects (x y : Responses ℝ) (score : ℝ → ℝ → ℝ) : Prop :=
  ∃ t, ∀ a b, (before x y a b → t < score a b) ∧
    (before y x b a → score a b < t)

variable {x y : Responses ℝ} {g h δ : ℝ}

/-- The two middle responses need not match. They determine the origin
for a single bias that is independent of the slot arrangement. -/
theorem current_bound (hx : Ranked x g δ) (hy : Ranked y (-h) δ) (hδ : 0 ≤ δ)
    {a b : ℝ} (hab : before x y a b) :
    δ ≤ drive g h a b - drive g h x.middle y.middle := by
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  unfold drive
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith

theorem reverse_bound (hx : Ranked x g δ) (hy : Ranked y (-h) δ) (hδ : 0 ≤ δ)
    {a b : ℝ} (hab : before y x b a) :
    drive g h a b - drive g h x.middle y.middle ≤ -δ := by
  have H := current_bound hy (h := -g) (by rwa [neg_neg]) hδ hab
  unfold drive at *
  linarith

/-- These polarities are necessary for any single affine threshold,
including different choices of bias. Fixing either input in the middle
slot also rules out reliance on just the other input's partner. -/
theorem required (ok : Selects x y (drive g h)) :
    0 < g * (x.early - x.late) ∧ 0 < h * (y.late - y.early) := by
  obtain ⟨t, ok⟩ := ok
  have p := (ok _ _).1 (Or.inl ⟨rfl,rfl⟩ : before x y x.early y.middle)
  have q := (ok _ _).2 (Or.inr (.inr ⟨rfl,rfl⟩) : before y x y.middle x.late)
  have u := (ok _ _).1 (Or.inr (.inr ⟨rfl,rfl⟩) : before x y x.middle y.late)
  have v := (ok _ _).2 (Or.inl ⟨rfl,rfl⟩ : before y x y.early x.middle)
  unfold drive at *
  constructor <;> linarith

/-- With two nonnegative afferents a strict threshold on the summed
current cannot separate both orders if both temporal effects have the
same direction. Time-varying transfer is outside this premise. -/
theorem same_sign_obstruction (hg : 0 ≤ g) (hh : 0 ≤ h)
    (same : (x.early ≤ x.late ∧ y.early ≤ y.late) ∨
            (x.late ≤ x.early ∧ y.late ≤ y.early)) :
    ¬ Selects x y (drive g h) := by
  intro ok
  obtain ⟨p,q⟩ := required ok
  rcases same with ⟨a,_⟩ | ⟨_,b⟩
  · exact p.not_ge (mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr a))
  · exact q.not_ge (mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr b))

/-- A common previous state is sufficient. Choose the bias so the
candidate equals the preceding state at the calibrated threshold.
Even if the update fraction changes with the input, the cell moves
toward the candidate without crossing it. -/
theorem signed_change (r u c m z b x t : ℝ) (rest : tanh t = x) :
    (x < step r u c m b z x ↔ t < m*x+z+b) ∧
    (step r u c m b z x < x ↔ m*x+z+b < t) := by
  have pos : 0 < fraction r u c z x := sigmoid_pos _
  have split : step r u c m b z x - x =
      fraction r u c z x * (tanh (m*x+z+b) - x) := by
    unfold step candidate
    ring
  constructor
  · rw [← sub_pos, split, mul_pos_iff_of_pos_left pos, sub_pos]
    exact (show x < tanh (m*x+z+b) ↔ _ by
      conv_lhs => lhs; rw [← rest]
      exact CellSelectivity.tanh_increasing.lt_iff_lt)
  · have neg (w : ℝ) : fraction r u c z x * w < 0 ↔ w < 0 := by
      constructor
      · intro H
        exact lt_of_not_ge (fun hw => (not_le_of_gt H) (mul_nonneg pos.le hw))
      · exact mul_neg_of_pos_of_neg pos
    rw [← sub_neg, split, neg, sub_neg]
    exact (show tanh (m*x+z+b) < x ↔ _ by
      conv_lhs => rhs; rw [← rest]
      exact CellSelectivity.tanh_increasing.lt_iff_lt)

/-- The gate can be different in every trial. From rest it cannot flip
the candidate's sign, so aggregate current errors smaller than δ are
tolerable. Other recurrent drive and prior cell activity require separate
checks in a running graph. -/
theorem cell (hx : Ranked x g δ) (hy : Ranked y (-h) δ) (hδ : 0 < δ)
    (r u c m : ℝ) (err : ℝ → ℝ → ℝ) (small : ∀ a b, |err a b| < δ) :
    Selects x y (fun a b =>
      step r u c m (-(drive g h x.middle y.middle))
        (drive g h a b + err a b) 0) := by
  refine ⟨0,fun a b => ?_⟩
  let z := drive g h a b + err a b
  let β := -(drive g h x.middle y.middle)
  have form : step r u c m β z 0 = fraction r u c z 0 * tanh (z+β) := by
    simp [step,candidate]
  have pos : 0 < fraction r u c z 0 := sigmoid_pos _
  change (before x y a b → 0 < step r u c m β z 0) ∧
    (before y x b a → step r u c m β z 0 < 0)
  rw [form]
  constructor
  · intro order
    have H : 0 < z+β := by
      dsimp [z,β]
      linarith [current_bound hx hy hδ.le order,(abs_lt.mp (small a b)).1]
    exact mul_pos pos (by simpa using CellSelectivity.tanh_increasing H)
  · intro order
    have H : z+β < 0 := by
      dsimp [z,β]
      linarith [reverse_bound hx hy hδ.le order,(abs_lt.mp (small a b)).2]
    exact mul_neg_of_pos_of_neg pos (by simpa using CellSelectivity.tanh_increasing H)

end
end NERVA.Dynamics.OrderCell
