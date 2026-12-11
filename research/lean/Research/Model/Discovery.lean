module

public import Mathlib.Data.Finset.Card
public section

/-! A task-independent model of hypothesis refinement. The oracle is arbitrary.
No particular program, training example or desired output occurs in this model. -/
namespace Research.Discovery

variable {H X Y : Type} [DecidableEq Y]

def refine (hs : Finset H) (predict : H → X → Y) (x : X) (y : Y) : Finset H :=
  hs.filter fun h => predict h x = y

theorem preserves (hs : Finset H) (predict : H → X → Y) (world : X → Y)
    (h : H) (present : h ∈ hs) (agrees : ∀ x, predict h x = world x) (x : X) :
    h ∈ refine hs predict x (world x) :=
  Finset.mem_filter.mpr ⟨present, agrees x⟩

theorem shrinks (hs : Finset H) (predict : H → X → Y) (x : X) (y : Y)
    (a b : H) (ha : a ∈ hs) (hb : b ∈ hs) (split : predict a x ≠ predict b x) :
    (refine hs predict x y).card < hs.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro sub
  exact split ((Finset.mem_filter.mp (sub ha)).2.trans (Finset.mem_filter.mp (sub hb)).2.symm)

-- Accuracy on the observations cannot establish extrapolation.
omit [DecidableEq Y] in
theorem ambiguity (predict : H → X → Y) (seen : Set X) (a b : H)
    (same : ∀ x ∈ seen, predict a x = predict b x) (z : X)
    (diff : predict a z ≠ predict b z) : z ∉ seen :=
  fun hz => diff (same z hz)

-- Time slots encode predictions and observations independently. A positive
-- pre-post interval shorter than the pair window identifies the same slot.
theorem coincidence (p o : ℕ) :
    (100 * p < 100 * o + 10 ∧ 100 * o + 10 ≤ 100 * p + 30) ↔ p = o := by
  omega

end Research.Discovery
