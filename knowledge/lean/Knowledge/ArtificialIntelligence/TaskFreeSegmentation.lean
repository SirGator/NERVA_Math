import Mathlib

/-!
# Unlabeled change detection and ambiguity

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.ArtificialIntelligence.TaskFreeSegmentation

def change (a b : ℝ) : ℝ := |b-a|
def alarm (θ a b : ℝ) : Prop := θ < change a b
theorem change_symmetric (a b : ℝ) : change a b = change b a := abs_sub_comm _ _
theorem no_change_no_alarm (θ a : ℝ) (h : 0 ≤ θ) : ¬ alarm θ a a := by simpa [alarm,change] using not_lt.mpr h
theorem larger_threshold_fewer_alarms (a b θ φ : ℝ) (h : θ ≤ φ) (ha : alarm φ a b) : alarm θ a b := lt_of_le_of_lt h ha
def SegmentIdentifiable (observe : S → O) (boundary : S → Bool) : Prop := ∃ detect : O → Bool, ∀ s, detect (observe s) = boundary s
theorem invisible_boundary (observe : S → O) (boundary : S → Bool) (x y : S) (ho : observe x = observe y) (hb : boundary x ≠ boundary y) : ¬ SegmentIdentifiable observe boundary := by
  rintro ⟨f,h⟩; apply hb; rw [← h x,← h y,ho]

end Knowledge.ArtificialIntelligence.TaskFreeSegmentation
