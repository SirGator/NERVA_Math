module

public import Mathlib

@[expose] public section

/-! Signed changes between exactly aligned endpoint codes. Physical
return requires an injective code or a separately established absence of
collisions among the relevant endpoints. No learner or policy is assumed. -/
namespace Research.ActionChoice.DirectedReturn

def delta {State Code : Type*} [AddCommGroup Code] (encode : State → Code)
    (source target : State) : Code := encode target - encode source

theorem projected_return_iff {State Code : Type*} [AddCommGroup Code] (encode : State → Code)
    (previous current next : State) :
    -delta encode previous current = delta encode current next ↔ encode next = encode previous := by
  rw [delta, delta, neg_sub, sub_left_inj, eq_comm]

theorem exact_return_iff {State Code : Type*} [AddCommGroup Code] (encode : State → Code)
    (injective : Function.Injective encode) (previous current next : State) :
    -delta encode previous current = delta encode current next ↔ next = previous :=
  (projected_return_iff encode previous current next).trans injective.eq_iff

/-- A change in the discarded coordinate can imitate a return exactly. -/
theorem projected_return_collision :
    -delta Prod.fst ((0, 0) : ℤ × ℤ) (1, 0) = delta Prod.fst ((1, 0) : ℤ × ℤ) (0, 1) ∧
      ((0, 1) : ℤ × ℤ) ≠ (0, 0) := by
  norm_num [delta]

/-- If the recorded endpoint and the prediction origin differ, their
offset is exactly the endpoint error allowed by this equality. -/
theorem unaligned_return_iff {State Code : Type*} [AddCommGroup Code] (encode : State → Code)
    (previous seenCurrent predictionOrigin next : State) :
    -delta encode previous seenCurrent = delta encode predictionOrigin next ↔
      delta encode previous next = delta encode seenCurrent predictionOrigin := by
  unfold delta
  rw [neg_sub, sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add]
  constructor <;> intro same <;> simpa [add_comm, eq_comm] using same

/-- The projected endpoint theorem also applies when an additive
receptor map acts directly on raw signed changes. -/
theorem additive_projection_iff {Frame Code : Type*} [AddCommGroup Frame] [AddCommGroup Code]
    (project : Frame →+ Code) (previous current next : Frame) :
    -project (current - previous) = project (next - current) ↔ project next = project previous := by
  simpa only [delta, map_sub] using projected_return_iff project previous current next

/-- Where every available continuation either waits or returns, banning
the immediate inverse leaves no transition to an unseen endpoint. -/
theorem only_wait_without_alternative {State Code Action : Type*} [AddCommGroup Code]
    (encode : State → Code) (injective : Function.Injective encode) (previous current : State)
    (successor : Action → State) (available : ∀ a, successor a = current ∨ successor a = previous)
    {a : Action} (nonreturn : -delta encode previous current ≠ delta encode current (successor a)) :
    successor a = current := by
  rcases available a with wait | back
  · exact wait
  · exact (nonreturn ((exact_return_iff encode injective previous current (successor a)).mpr back)).elim

end Research.ActionChoice.DirectedReturn
