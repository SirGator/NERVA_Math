module

public import Mathlib

@[expose] public section

/-! LR-0074 · NSCRD. Contact identities count even when endpoints coincide. -/
namespace Research.Scaling.Foundations

structure Circuit (n s : ℕ) where
  src : Fin s → Fin n
  dst : Fin s → Fin n
  delayUs : Fin s → ℕ
  positive : ∀ i, 0 < delayUs i

structure Cost where
  cells : ℕ
  contacts : ℕ
  bytes : ℕ
  wallUs : ℕ

def within (x y : Cost) : Prop :=
  x.cells ≤ y.cells ∧ x.contacts ≤ y.contacts ∧ x.bytes ≤ y.bytes ∧ x.wallUs ≤ y.wallUs

def dominates (x y : Cost) := within x y ∧ ¬ within y x

structure Outcome where
  cost : Cost
  error : ℚ
  latencyUs : ℕ
  retention : ℚ
  silent : ℚ
  saturated : ℚ

def accepts (limit run : Outcome) : Prop :=
  within run.cost limit.cost ∧ run.error ≤ limit.error ∧ run.latencyUs ≤ limit.latencyUs ∧
  limit.retention ≤ run.retention ∧ run.silent ≤ limit.silent ∧ run.saturated ≤ limit.saturated

theorem tighter {a b x : Outcome} (hab : accepts b a) (hx : accepts a x) : accepts b x := by
  unfold accepts within at *
  obtain ⟨⟨_,_,_,_⟩,_,_,_,_,_⟩ := hab
  obtain ⟨⟨_,_,_,_⟩,_,_,_,_,_⟩ := hx
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> first | omega | linarith

end Research.Scaling.Foundations
