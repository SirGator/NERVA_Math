import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Field.Rat

/-! H122. One already emitted copy spike, delivered normally, rerouted to
the next owner group, or withheld from every recipient. The table must be
checked independently. Slots are indexed by region after grouping the 256
receivers. A common cell history, source spike, gain and fixed continuation
are required to isolate the effect of recipient identity. -/
namespace Research.TerminalCopyContrast

abbrev Port := Fin 29
abbrev Region := Fin 8
abbrev Slot := Region × Fin 32

def rotate : Equiv.Perm Port := Equiv.addRight 1

theorem next_index (p : Port) : (rotate p).val = (p.val + 1) % 29 := rfl

theorem moved (p : Port) : p ≠ rotate p := by
  intro eq
  have h := congrArg Fin.val eq
  rw [next_index] at h
  omega

variable {Cell : Type} [DecidableEq Cell] (table : Port × Slot → Cell)
variable (unique : Function.Injective table)

def group (p : Port) : Finset Cell := Finset.univ.image fun i => table (p,i)

def regional (p : Port) (r : Region) : Finset Cell :=
  Finset.univ.image fun i : Fin 32 => table (p,r,i)

def budget (gain : ℚ) (s : Finset Cell) := (s.card, ∑ _c ∈ s, gain)

include unique in
theorem no_overlap {p q : Port} (ne : p ≠ q) :
    Disjoint (group table p) (group table q) := by
  apply Finset.disjoint_left.mpr
  intro c hp hq
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hq
  exact ne (congrArg Prod.fst (unique (hi.trans hj.symm)))

include unique in
theorem preserved (π : Equiv.Perm Port) (p : Port) (gain : ℚ) :
    budget gain (group table (π p)) = (256,256*gain) ∧
    ∀ r, budget gain (regional table (π p) r) = (32,32*gain) := by
  constructor
  · have inj : Function.Injective (fun i : Slot => table (π p,i)) :=
      fun _ _ h => congrArg Prod.snd (unique h)
    simp [budget, group, Finset.card_image_of_injective _ inj, Slot, Region]
  · intro r
    have inj : Function.Injective (fun i : Fin 32 => table (π p,r,i)) :=
      fun _ _ h => congrArg (fun z : Port × Slot => z.2.2) (unique h)
    simp [budget, regional, Finset.card_image_of_injective _ inj]

include unique in
omit [DecidableEq Cell] in
theorem rotated_table (π : Equiv.Perm Port) :
    Function.Injective (fun z : Port × Slot => table (π z.1,z.2)) := by
  intro x y h
  have eq := unique h
  have same := congrArg Prod.snd eq
  exact Prod.ext (π.injective (congrArg Prod.fst eq)) same

include unique in
theorem matched (p : Port) (gain : ℚ) :
    Disjoint (group table p) (group table (rotate p)) ∧
    budget gain (group table p) = budget gain (group table (rotate p)) ∧
    ∀ r, budget gain (regional table p r) = budget gain (regional table (rotate p) r) := by
  have a := preserved table unique (Equiv.refl Port) p gain
  have b := preserved table unique rotate p gain
  exact ⟨no_overlap table unique (moved p), a.1.trans b.1.symm,
    fun r => (a.2 r).trans (b.2 r).symm⟩

variable {Memory Out : Type}

/-- response c holds everything else at c fixed. The bit indicates
receipt of this one pulse. The subsequent observation may depend on all
cells, including through later recurrence, but receives no routing flag.
For offline replay use a time at or before the first different action. -/
def after (response : Cell → Bool → Memory) (s : Finset Cell) : Cell → Memory :=
  fun c => response c (decide (c ∈ s))

/-- Under the separately checked exclusion of direct motor sources,
their own simultaneous local response is unchanged for all routes and
for omission. This places no restriction on later recurrent effects. -/
theorem motor_source (isSource : Cell → Prop) (excluded : ∀ z, ¬isSource (table z))
    (p : Port) (response : Cell → Bool → Memory) (c : Cell) (hc : isSource c) :
    after response (group table p) c = after response ∅ c := by
  have off : c ∉ group table p := by
    intro mem
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
    exact excluded (p,i) (hi.symm ▸ hc)
  simp [after,off]

include unique in
theorem location (p : Port) (gain : ℚ) (response : Cell → Bool → Memory)
    (observe : (Cell → Memory) → Out)
    (changed : observe (after response (group table p)) ≠
               observe (after response (group table (rotate p)))) :
    (¬∃ via : (ℕ × ℚ) → (Region → ℕ × ℚ) → Out,
       ∀ k, observe (after response (group table k)) =
         via (budget gain (group table k)) (fun r => budget gain (regional table k r))) ∧
    ∃ c ∈ group table p ∪ group table (rotate p), response c true ≠ response c false := by
  constructor
  · rintro ⟨via,h⟩
    obtain ⟨_,total,regions⟩ := matched table unique p gain
    apply changed
    exact (h p).trans ((congrArg₂ via total (funext regions)).trans (h (rotate p)).symm)
  · apply Classical.byContradiction
    intro absent
    have same (c : Cell) (hc : c ∈ group table p ∪ group table (rotate p)) :
        response c true = response c false :=
      Classical.byContradiction fun diff => absent ⟨c,hc,diff⟩
    apply changed
    apply congrArg observe
    funext c
    by_cases h : c ∈ group table p
    · have off := Finset.disjoint_left.mp (no_overlap table unique (moved p)) h
      simpa [after,h,off] using same c (Finset.mem_union.mpr (Or.inl h))
    · by_cases g : c ∈ group table (rotate p)
      · simpa [after,h,g] using (same c (Finset.mem_union.mpr (Or.inr g))).symm
      · simp [after,h,g]

/-- Every group contains its first receiver. -/
theorem first_mem (p : Port) : table (p,0) ∈ group table p :=
  Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩

include unique in
/-- A detector of any arrival reacts to omission but ignores every
permutation. The full internal sets of activated cells are different. -/
theorem omission_only (p : Port) :
    let read := fun s : Finset Cell => decide (0 < s.card)
    group table p ≠ group table (rotate p) ∧
    read (group table p) ≠ read ∅ ∧
    ∀ q, read (group table p) = read (group table q) := by
  intro read
  have yes (q : Port) : read (group table q) = true :=
    decide_eq_true (Finset.card_pos.mpr ⟨_,first_mem table q⟩)
  refine ⟨?_, by rw [yes]; simp [read], fun q => (yes p).trans (yes q).symm⟩
  intro same
  have off := Finset.disjoint_left.mp (no_overlap table unique (moved p)) (first_mem table p)
  exact off (same ▸ first_mem table p)

include unique in
/-- A readout of just one recipient can ignore omission yet respond
to rotation. This requires neither key semantics nor learned behavior. -/
theorem single_receiver (p : Port) :
    let read := fun s : Finset Cell => decide (table (rotate p,0) ∈ s)
    read (group table p) = read ∅ ∧ read (group table p) ≠ read (group table (rotate p)) := by
  have yes := first_mem table (rotate p)
  have no := Finset.disjoint_left.mp (no_overlap table unique (moved p).symm) yes
  simp [yes,no]

end Research.TerminalCopyContrast
