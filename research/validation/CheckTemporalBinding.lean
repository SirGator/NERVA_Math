import Research.Integration.TemporalBinding

/-! LR-0069. Beide Belegungen der Signale, Einzelstelle und zweite Insel. -/

namespace Research.Validation.TemporalBinding

open Research.Integration.TemporalBinding

example (first : Bool) :
    ReadBoth (course first 0 1 2) first (fun i => decide (i = 0)) 0 0 := by
  rw [learned_joint_iff (by decide) (by decide) (by decide) first _ (by decide)]
  intro i
  simp

example (first : Bool) :
    ¬ ReadBoth (course first 0 1 2) first (fun i => decide (i ≤ 3 ∨ i = 9)) 0 3 := by
  rw [learned_joint_iff (by decide) (by decide) (by decide) first _ (by decide)]
  intro h
  have := h 9
  simp at this

example (first : Bool) (hs : Nat → List Bool)
    (inside : ∀ i, 9 ≤ i → i ≤ 25 → (hs i).length = 8 ∧ 6 ≤ (hs i).count true)
    (outside : ∀ i, i < 9 ∨ 25 < i → (hs i).count true ≤ 3) :
    ReadBoth (course first 0 1 2) first (supportMask hs) 9 25 :=
  transfer_by_support (by decide) (by decide) (by decide) first hs (by decide) inside outside

example : supportMask (fun _ => [true, true, true, true, true, false, false, false]) 0 = false ∧
    supportMask (fun _ => [false, false, false, true, true, true, true, true]) 0 = true := by
  decide

end Research.Validation.TemporalBinding
