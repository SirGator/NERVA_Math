module

public import Mathlib

@[expose] public section

/-! A positive temporal pair is a hypothesis of equivalence, including
the possibility that two unrelated stimuli followed one another. -/
namespace Research.Generalization.TemporalAbstraction

variable {X R : Type*} (pair : X → X → Prop)

theorem extends_to_paths (code : X → R) :
    (∀ a b, pair a b → code a = code b) ↔
      ∀ a b, Relation.EqvGen pair a b → code a = code b := by
  constructor
  · intro h a b link
    induction link with
    | rel x y edge => exact h x y edge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ab bc => exact ab.trans bc
  · exact fun h a b edge => h a b (.rel a b edge)

theorem bridge_forces_collision (code : X → R) (consistent : ∀ a b, pair a b → code a = code b)
    {a b u v : X} (left : Relation.EqvGen pair a u) (right : Relation.EqvGen pair b v)
    (bridge : pair u v) : code a = code b := by
  have h := (extends_to_paths pair code).mp consistent
  exact (h a u left).trans ((consistent u v bridge).trans (h b v right).symm)

/-- No order-blind sum can distinguish reversed episodes. -/
theorem sum_forgets_order {M : Type*} [AddCommMonoid M] (pulse : X → M)
    (read : M → R) (a b : X) :
    read (pulse a + pulse b) = read (pulse b + pulse a) := by rw [add_comm]

end Research.Generalization.TemporalAbstraction
