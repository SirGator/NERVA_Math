import Research.Ladder

open Research.Ladder
open Exclusivity Retention Masks Timing

private def pool := [0,1,2,3]
private def clean : Raw := fun i => [3,4,8,2].getD i 0
private def noisy : Raw := fun i => [1,2,8,4].getD i 0
example : stableMask pool clean noisy 0 = 1 := by decide
example : stableMask pool clean noisy 1 = 0 := by decide
example : stableMask pool clean noisy 2 = 8 := by decide
example : stableMask pool clean noisy 3 = 0 := by decide
example : onlyMask [0,1] clean 0 = 3 ∧ onlyMask pool clean 0 = 1 := by decide
example : clear (stableMask pool clean noisy 0) 1 = 0 := by decide
example : clear (stableMask pool clean noisy 0) 2 = 1 := by decide
example : key 256 15 255 = 4095 := by decide
example : key 256 15 0 ≠ key 256 0 0 := by decide
example : ¬ passes ∅ (fun _ => {1}) := by simp [passes]
example : (follow ∅ 0 {1,2} []).card = 2 := by decide
example : (follow {0,1} 0 {1} [trial 8 clean noisy]) = ∅ := by decide
example : (follow {0,1} 0 {0} [trial 8 clean noisy]) = {0} := by decide
example : ∀ x : Bool, (!(!x)) = x := by decide
example (p : Fin 4 ≃ Fin 4) : ((id : Fin 4 → Fin 4) ∘ p.symm) ∘ (p ∘ id) = id ∘ id :=
  Composition.relabeling id id p

example (f u : Fin 4 → Fin 4) (x : Fin 4) (h : u x = f x) :
    u x = f x ∧ id (u x) = id (f x) :=
  (Composition.correct_chain f u id id x).mpr ⟨h,rfl⟩
