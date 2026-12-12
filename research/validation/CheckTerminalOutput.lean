import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! H127. A marks the four system-output lines. Its complement B contains
the cursor, prompt and all other pixels. Tests change images only, with
identical checkpoint, Enter copy, clock, random state and decoder. -/
namespace Research.TerminalOutput

variable {P C Wire Value Out : Type}

def lines (y : ℕ) := decide (302 ≤ y ∧ y < 378)

theorem four_lines (y : ℕ) :
    lines y = true ↔ ∃ r : Fin 4, 302 + 19*r.val ≤ y ∧ y < 302 + 19*(r.val+1) := by
  simp only [lines,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨(y-302)/19,by omega⟩,by dsimp; omega⟩
  · rintro ⟨r,h⟩
    omega

/-- The selected part is A when part=true and B otherwise. The other
part stays fixed at context. Each flag picks the old or the new image. -/
def mix (A : P → Bool) (old new : P → C) (part context on : Bool) : P → C :=
  fun p => if (if A p = part then on else context) then new p else old p

variable (A : P → Bool) (old new : P → C)

theorem originals (part : Bool) :
    mix A old new part false false = old ∧ mix A old new part true true = new := by
  constructor <;> funext p <;> simp [mix]

theorem swap (a b : Bool) : mix A old new true b a = mix A old new false a b := by
  funext p
  cases h : A p <;> simp [mix,h]

theorem exact_support (part context : Bool) (p : P) :
    mix A old new part context false p ≠ mix A old new part context true p ↔
      A p = part ∧ old p ≠ new p := by
  by_cases h : A p = part <;> simp [mix,h]

/-- Every delivered channel in each of the 32 integration ticks. -/
abbrev Signals (Wire Value : Type) := Fin 32 → Wire → Value

theorem earliest (u v : Signals Wire Value) (diff : u ≠ v) :
    ∃ t, (∀ j < t, u j = v j) ∧ ∃ c, u t c ≠ v t c := by
  classical
  let d := Finset.univ.filter fun t => u t ≠ v t
  have someTick : d.Nonempty := by
    by_contra absent
    apply diff
    funext t
    by_contra ne
    exact absent ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
  refine ⟨d.min' someTick,?_,?_⟩
  · intro j hj
    by_contra ne
    exact (not_le_of_gt hj) (Finset.min'_le d j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
  · by_contra absent
    apply (Finset.mem_filter.mp (d.min'_mem someTick)).2
    exact funext fun c => Classical.byContradiction fun ne => absent ⟨c,ne⟩

/-- Fixing the history gives the two common deterministic maps below.
Only a complete input trace through which the decision factors qualifies.
A difference in aggregated per-tick counts is not required. -/
theorem necessary (sensor : (P → C) → Signals Wire Value)
    (read : Signals Wire Value → Out) (part context : Bool)
    (changed : read (sensor (mix A old new part context false)) ≠
               read (sensor (mix A old new part context true))) :
    let u := sensor (mix A old new part context false)
    let v := sensor (mix A old new part context true)
    (∃ p, A p = part ∧ old p ≠ new p) ∧
    ∃ t, (∀ j < t, u j = v j) ∧ ∃ c, u t c ≠ v t c := by
  have diff := fun h => changed (congrArg read h)
  refine ⟨?_,earliest _ _ diff⟩
  apply Classical.byContradiction
  intro absent
  apply diff
  apply congrArg sensor
  funext p
  exact Classical.byContradiction fun h => absent ⟨p,(exact_support A old new part context p).mp h⟩

/-- If the original choices coincide, each nontrivial mixed response
differs from both originals. Thus it witnesses both an A effect in one
context and a B effect in the opposite context. No numeric key encoding. -/
theorem diagonal (f : Bool → Bool → Out) (same : f false false = f true true) :
    (f true true ≠ f false true ↔ f false true ≠ f false false) ∧
    (f true false ≠ f false false ↔ f true true ≠ f true false) := by
  rw [same]
  exact ⟨ne_comm,ne_comm⟩

/-- Two pixels suffice. A change to either part alone changes the key,
while updating the whole image leaves the key unchanged. -/
theorem cancellation :
    let read := fun frame : Bool → Bool => frame true != frame false
    let response := fun a b => read (mix id (fun _ => false) (fun _ => true) true b a)
    response false false = response true true ∧
    response true true ≠ response false true ∧ response true false ≠ response false false ∧
    response true true ≠ response true false ∧ response false true ≠ response false false := by
  decide

end Research.TerminalOutput
