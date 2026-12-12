import Research.Model.PairedMotor

/-! Synthetic worlds used by the evaluator alone. No fixture controls a VM. -/
namespace Research.PairedMotor.Check

-- A common first event followed by different choices, even though the
-- discriminating cue is already gone at the second decision.
def delay (s v : Bool) := (v, s)
def flash (early : Bool) (keys : List Bool) := early && keys.isEmpty

example : (run delay (flash true) false 2).2 = [false, true] ∧
    (run delay (flash false) false 2).2 = [false, false] ∧
    seen delay (flash true) false 1 = seen delay (flash false) false 1 := by decide

example : (run delay (flash true) false 1).1 ≠ (run delay (flash false) false 1).1 ∧
    Witness delay (flash true) (flash false) false 1 := by
  exact (branch_requires_context delay (flash true) (flash false) false [false]
    (a := true) (b := false) [] [] (by decide) (by decide) (by decide)).2 (by decide)

-- A contrast in the *following* view is too late to support the first key.
def echo (s : Unit) (v : Bool) := (s, v)
def plain (ks : List Bool) := ks.getLast?.getD false
def swapped := layout plain (Equiv.swap false true)

example : contrast echo plain swapped () 1 = false ∧
    contrast echo plain swapped () 2 = true ∧
    (run echo plain () 2).2 = [false, false] ∧
    (run echo swapped () 2).2 = [false, true] := by decide

-- A paired budget can be sharp, including duplicate trial parameters.
-- With horizons 1, 1, 2 the maximum is 3 + 1 = 4 successes out of 6.
def accepts (answer : Bool) (_ : Nat) (r : Unit × List Bool) := r.2.getLast? == some answer

example : [1, 1, 2].countP (fun n => accepts false n (run echo plain () n)) +
    [1, 1, 2].countP (fun n => accepts true n (run echo swapped () n)) = 4 := by decide

example (c : Unit → Bool → Unit × Bool) :
    [1, 1, 2].countP (fun n => accepts false n (run c plain () n)) +
    [1, 1, 2].countP (fun n => accepts true n (run c swapped () n)) ≤ 4 := by
  apply (paired_budget c [1, 1, 2] (fun _ => ()) (fun _ => plain) (fun _ => swapped)
    id (accepts false) (accepts true) (by
      intro _ x h
      simp [accepts] at h ⊢
      simp [h])).trans
  have early : contrast c plain swapped () 1 = false := by
    simp [contrast, seen, run, Grounding.dialogue, swapped, layout]
  simp only [List.countP_cons, List.countP_nil, List.length_cons, List.length_nil, id_eq, early]
  split <;> decide

-- A state changing on every step does not undo a sensor collision.
def tick (s v : Nat) := (s + 1, v)
example (rounds duration : Nat) :
    run tick (fun _ => Grounding.meanTile [0, 255]) 0 (rounds * duration) =
    run tick (fun _ => Grounding.meanTile [255, 0]) 0 (rounds * duration) := by
  apply repetition tick 0 Grounding.meanTile (fun _ => [0, 255]) (fun _ => [255, 0])
  intro _ _
  decide

-- No complete identification of arbitrary permutations of seven ports
-- from six decisions (at most five observable effects), even with memory.
example {S V : Type} (c : S → V → S × Fin 7) (s : S) (screen : World V (Fin 7))
    (read : S × List (Fin 7) → Equiv.Perm (Fin 7)) :
    ¬∀ p, read (run c (layout screen p) s 6) = p := by
  intro accurate
  have bound := (coverage c s screen (Equiv.refl _) 5 read accurate).2
  simp at bound

-- Equal exposure time. The second schedule touches just one port twice.
example : ∃ read : List (Fin 3) → Equiv.Perm (Fin 3), ∀ p : Equiv.Perm (Fin 3),
    read ([0, 1].map (id ∘ p)) = p := by
  rw [ideal_layout_iff _ _ Function.injective_id]
  decide

example : ¬∃ read : List (Fin 3) → Equiv.Perm (Fin 3), ∀ p : Equiv.Perm (Fin 3),
    read ([0, 0].map (id ∘ p)) = p := by
  rw [ideal_layout_iff _ _ Function.injective_id]
  decide

-- Even complete motor coverage can fail if the sensor erases the effects.
example : ¬∃ read : List Unit → Equiv.Perm Bool, ∀ p : Equiv.Perm Bool,
    read ([false, true].map (fun x => (fun _ : Bool => ()) (p x))) = p := by
  rintro ⟨read, exactFor⟩
  have eq : Equiv.refl Bool = Equiv.swap false true :=
    (exactFor (Equiv.refl Bool)).symm.trans (exactFor (Equiv.swap false true))
  have contra := congrArg (fun p : Equiv.Perm Bool => p false) eq
  simp at contra

end Research.PairedMotor.Check
