module

public import Research.AESM.StructuralPlasticity
public import Research.AESM.GrowthEfficiency

@[expose] public section

/-! LR-0077. Protection of a contact identity is weaker than protection
of a discriminative response. All counters below are measured in epochs. -/
namespace Research.AESM.MemoryProtection

open StructuralPlasticity GrowthEfficiency

/-- A lease granted at time start bars pruning before start+duration.
The second condition uses the latest use time, with no reset in between. -/
def eligible (start duration lastUse idle now : ℕ) : Prop :=
  start + duration ≤ now ∧ lastUse + idle ≤ now

theorem first_eligible (start duration lastUse idle now : ℕ) :
    eligible start duration lastUse idle now ↔ max (start+duration) (lastUse+idle) ≤ now :=
  max_le_iff.symm

theorem lease_shields {start duration lastUse idle now : ℕ} (early : now < start+duration) :
    ¬ eligible start duration lastUse idle now := by unfold eligible; omega

theorem survives (live retired born : ℕ → Finset ℕ) (e n : ℕ)
    (initial : e ∈ live 0)
    (update : ∀ i < n, live (i+1) = renew (live i) (retired i) (born i))
    (safe : ∀ i < n, e ∉ retired i) : e ∈ live n := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    rw [update n (by omega)]
    have prev := ih (fun i h => update i (by omega)) (fun i h => safe i (by omega))
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨prev,safe n (by omega)⟩))

theorem protected_load {old retired born keep : Finset ℕ} {cap : ℕ}
    (live : keep ⊆ old) (safe : Disjoint keep retired) (new : Disjoint old born)
    (room : (renew old retired born).card ≤ cap) : keep.card + born.card ≤ cap := by
  rw [← Finset.card_union_of_disjoint (new.mono_left live)]
  refine (Finset.card_le_card ?_).trans room
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact Finset.mem_union.mpr (Or.inl
      (Finset.mem_sdiff.mpr ⟨live h,Finset.disjoint_left.mp safe h⟩))
  · exact Finset.mem_union.mpr (Or.inr h)

theorem lost_specificity :
    ∃ a b : Probe, a.a = b.a ∧ a.b ⊆ b.b ∧
      (selectA a).Nonempty ∧ selectA b = ∅ :=
  ⟨⟨{0},∅⟩,⟨{0},{0}⟩,by decide⟩

/-- Protection tests the counter at the start of an epoch. Without
renewal the first unprotected epoch is exactly the initial duration. -/
theorem countdown (hold : ℕ → ℕ) (noRefresh : ∀ i, hold (i+1) = hold i - 1) (n : ℕ) :
    0 < hold n ↔ n < hold 0 := by
  have eq : hold n = hold 0 - n := by
    induction n with
    | zero => simp
    | succ i ih => rw [noRefresh,ih,Nat.sub_sub]
  rw [eq]
  omega

end Research.AESM.MemoryProtection
