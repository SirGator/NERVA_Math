import Research.Model.Observation

/-! Scheduling local delayed updates when the third factor vanishes.
The decay operation is arbitrary, so rounding at every batch is retained.
A carry, a history-dependent diagnostic or a non-neutral response need a
different argument. These are conditions on an implementation. -/
namespace Research.Observation.Neutral
variable {Weight Tag Time : Type}

structure Local (W T A : Type) where
  weight : W
  tag : T
  atTime : A

def advance (decay : Tag → Time → Time → Tag)
    (publish : Weight → Tag → Time → Time → Weight)
    (s : Local Weight Tag Time) (t : Time) : Local Weight Tag Time :=
  ⟨publish s.weight s.tag s.atTime t, decay s.tag s.atTime t, t⟩

def advanceNeutral (decay : Tag → Time → Time → Tag)
    (s : Local Weight Tag Time) (t : Time) : Local Weight Tag Time :=
  ⟨s.weight, decay s.tag s.atTime t, t⟩

theorem exact_steps (decay : Tag → Time → Time → Tag)
    (publish : Weight → Tag → Time → Time → Weight)
    (s : Local Weight Tag Time) (ts : List Time)
    (neutral : ∀ a prev next, publish s.weight a prev next = s.weight) :
    ts.foldl (advance decay publish) s = ts.foldl (advanceNeutral decay) s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons, advance, neutral]
    exact ih _ neutral

-- Dropping the decay is not permitted, even for a frozen weight.
theorem frozen_tag :
    (advanceNeutral (fun n _ _ : Nat => n / 2) (⟨7, 5, 0⟩ : Local Nat Nat Nat) 1).tag ≠ 5 := by
  decide

-- Unobserved intermediate boundaries still matter for rounded arithmetic.
theorem rounding :
    (3 : Nat) * 2 / 3 * 2 / 3 ≠ (3 : Nat) * 4 / 9 ∨
    (7 : Nat) * 2 / 3 * 2 / 3 ≠ (7 : Nat) * 4 / 9 := by decide

-- Zero new input cannot erase the effects of pending contributions.
theorem carry : ∃ w c : Nat, w + (c + 0) ≠ w := ⟨0, 1, by decide⟩

-- A change of architecture accompanied by a change of update rule
-- does not identify which change caused the difference.
theorem confounded : ∃ a b : Bool → Bool → Bool,
    (∀ x, a x x = b x x) ∧ (a true false ≠ b true false) :=
  ⟨fun x _ => x, fun _ y => y, fun _ => rfl, by decide⟩

end Research.Observation.Neutral
