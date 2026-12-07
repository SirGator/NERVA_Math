import Mathlib

/-!
# Incompatible goals and state-dependent action selection

Sources / inspiration: MATHLIB, LEGG.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Intelligence.GoalConflict

def Satisfiable (goal : S → Prop) : Prop := ∃ s, goal s
def Compatible (g h : S → Prop) : Prop := ∃ s, g s ∧ h s
theorem compatible_individually (g h : S → Prop) (hc : Compatible g h) : Satisfiable g ∧ Satisfiable h := by obtain ⟨s,hg,hh⟩ := hc; exact ⟨⟨s,hg⟩,⟨s,hh⟩⟩
theorem opposite_goals_incompatible (g : S → Prop) : ¬ Compatible g (fun s => ¬ g s) := by rintro ⟨s,h,hn⟩; exact hn h
theorem individual_not_joint : Satisfiable (fun b : Bool => b = true) ∧ Satisfiable (fun b : Bool => b = false) ∧ ¬ Compatible (fun b : Bool => b = true) (fun b : Bool => b = false) := by
  refine ⟨⟨true,rfl⟩,⟨false,rfl⟩,?_⟩; rintro ⟨b,h₁,h₂⟩; cases b <;> simp_all
def EndogenousGoalSelectionTarget (choose : S → G) (feasible : S → G → Prop) : Prop := ∀ s, feasible s (choose s)

end Knowledge.Intelligence.GoalConflict
