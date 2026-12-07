import Mathlib

/-!
# Monotone threshold cascades on finite networks

Sources / inspiration: MATHLIB, AVALANCHES.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Emergence.ThresholdCascades

open Finset
variable {V : Type*} [DecidableEq V]
def drive (w : V → V → ℝ) (active : Finset V) (v : V) : ℝ := ∑ u ∈ active, w u v
def Activated (w : V → V → ℝ) (θ : V → ℝ) (active : Finset V) (v : V) : Prop := θ v ≤ drive w active v
theorem drive_empty (w : V → V → ℝ) (v : V) : drive w ∅ v = 0 := by simp [drive]
theorem drive_insert (w : V → V → ℝ) (s : Finset V) (u v : V) (h : u ∉ s) : drive w (insert u s) v = w u v+drive w s v := by simp [drive,h]
theorem drive_monotone (w : V → V → ℝ) (s t : Finset V) (v : V) (h : s ⊆ t) (hw : ∀ u, 0 ≤ w u v) : drive w s v ≤ drive w t v := by unfold drive; exact Finset.sum_le_sum_of_subset_of_nonneg h (fun u _ _ => hw u)
theorem activation_monotone (w : V → V → ℝ) (θ : V → ℝ) (s t : Finset V) (v : V) (h : s ⊆ t) (hw : ∀ u, 0 ≤ w u v) (ha : Activated w θ s v) : Activated w θ t v := ha.trans (drive_monotone w s t v h hw)
def CascadeTarget (w : V → V → ℝ) (θ : V → ℝ) (active : Finset V) (target : Finset V) : Prop := ∀ v ∈ target, Activated w θ active v

end Knowledge.Emergence.ThresholdCascades
