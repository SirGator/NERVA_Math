module

public import Mathlib

@[expose] public section

/-! LR-0074 · NSCRD. Small witnesses for false extrapolations. -/
namespace Research.Scaling.Counterexamples

theorem sampling_alias :
    ∃ x y : ℕ → Bool, x ≠ y ∧ ∀ t, x (2*t) = y (2*t) := by
  refine ⟨fun _ => false, fun n => decide (n = 1), ?_, ?_⟩
  · intro h
    have := congrFun h 1
    contradiction
  · intro t
    simp [show 2*t ≠ 1 by omega]

theorem discrete_compression :
    Function.Injective (fun x : Fin 2 × Fin 2 => x.1.val + 2*x.2.val) := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem nonmonotone_size :
    ∃ ok : ℕ → Prop, ok 512 ∧ ¬ ok 1024 ∧ ok 2048 :=
  ⟨fun n => n = 512 ∨ n = 2048, Or.inl rfl, by decide, Or.inr rfl⟩

theorem conservative_merge :
    ∃ a b c d : ℕ, (a,b) ≠ (c,d) ∧ a+b = c+d := by
  exact ⟨1,2,2,1,by decide⟩

end Research.Scaling.Counterexamples
