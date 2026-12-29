module

public import Mathlib.Data.Set.Basic

/-!
# Group interventions on aligned histories

A subset identifies the state groups copied from history B, with
everything else taken from A. The response includes the effect of
running the common continuation afterwards. It can take more than two
values. These statements concern the observation at one fixed pair
of histories and one intervention time.
-/

@[expose] public section

namespace NERVA.Dynamics.BranchTransfer

variable {I X Y : Type*}

/-- Coordinate-wise transfer of arbitrary state, including local histories. -/
noncomputable def transfer (a b : I → X) (s : Set I) (i : I) : X := by
  classical
  exact if i ∈ s then b i else a i

theorem endpoints (a b : I → X) :
    transfer a b ∅ = a ∧ transfer a b Set.univ = b := by
  constructor <;> funext i <;> simp [transfer]

theorem reverse (a b : I → X) (s : Set I) :
    transfer a b s = transfer b a sᶜ := by
  classical
  funext i
  by_cases h : i ∈ s <;> simp [transfer, h]

variable (reply : Set I → Y) (left right : Y)

/-- Transferring this group alone switches A to the target of B.
Transferring the same group in the other direction also works. -/
def Switches (i : I) : Prop :=
  reply {i} = right ∧ reply {i}ᶜ = left

/-- All combinations follow the source of a single group. -/
def Follows (i : I) : Prop :=
  ∀ s, (i ∈ s → reply s = right) ∧ (i ∉ s → reply s = left)

/-- Adding B groups cannot lose B's target. Removing B groups cannot
lose A's target. Other answers are allowed. This is a hypothesis. -/
def Consistent : Prop :=
  ∀ s t, s ⊆ t → (reply s = right → reply t = right) ∧
    (reply t = left → reply s = left)

theorem follows_switches (i : I) (h : Follows reply left right i) :
    Switches reply left right i :=
  ⟨(h {i}).1 rfl, (h {i}ᶜ).2 fun hn => hn rfl⟩

/-- A bidirectional single-group intervention suffices to determine the
entire table under this monotonicity assumption. A failure of the full
table despite a successful switch refutes the assumption. -/
theorem switches_iff_follows (mono : Consistent reply left right) (i : I) :
    Switches reply left right i ↔ Follows reply left right i := by
  refine ⟨?_, follows_switches reply left right i⟩
  rintro ⟨yes, no⟩ s
  constructor
  · intro hs
    have sub : ({i} : Set I) ⊆ s := by
      intro j hj
      have h : j = i := hj
      exact h.symm ▸ hs
    exact (mono {i} s sub).1 yes
  · intro hs
    have sub : s ⊆ {i}ᶜ := by
      intro j hj heq
      have h : j = i := heq
      exact hs (h ▸ hj)
    exact (mono s {i}ᶜ sub).2 no

theorem follows_unique (ne : left ≠ right) {i j : I}
    (hi : Follows reply left right i) (hj : Follows reply left right j) :
    i = j := by
  by_contra hij
  have a := (hi {j}).2 (fun h => hij h)
  have b := (hj {j}).1 rfl
  exact ne (a.symm.trans b)

theorem overlapping_switches (ne : left ≠ right) {i j : I} (distinct : i ≠ j)
    (hi : Switches reply left right i) (hj : Switches reply left right j) :
    ¬ Consistent reply left right := by
  intro mono
  apply distinct
  exact follows_unique reply left right ne
    ((switches_iff_follows reply left right mono i).mp hi)
    ((switches_iff_follows reply left right mono j).mp hj)

end NERVA.Dynamics.BranchTransfer
