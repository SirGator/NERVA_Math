module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Incoming contacts between parts of a recurrent core

A contact has one source and one target. Each row is a finite set of
sources, ruling out parallel contacts. Self-contacts are excluded.
The characterization below is for distinct inputs of one cell. Extra
constraints on outgoing degrees, polarity or reachability can restrict
the choices further.
-/

namespace NERVA.Token.BridgeBudget

variable {V : Type*} [DecidableEq V]

/-- Every input beyond the available local sources must cross a boundary. -/
theorem necessary {part inputs : Finset V} {target : V} (member : target ∈ part)
    (noSelf : target ∉ inputs) :
    inputs.card - (part.card - 1) ≤ (inputs \ part).card := by
  have h : part ∩ inputs ⊆ part.erase target := by
    intro x hx
    obtain ⟨hp, hi⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => noSelf (h ▸ hi), hp⟩
  have cap := Finset.card_le_card h
  rw [Finset.card_erase_of_mem member] at cap
  rw [Finset.card_sdiff]
  omega

/-- An exact row with the requested number of external sources exists
iff both source pools have sufficient capacity. -/
theorem feasible_iff {part pool : Finset V} {target : V}
    (member : target ∈ part) (inside : part ⊆ pool) (d b : ℕ) :
    (∃ inputs ⊆ pool, target ∉ inputs ∧ inputs.card = d ∧ (inputs \ part).card = b) ↔
      b ≤ d ∧ d - b ≤ part.card - 1 ∧ b ≤ (pool \ part).card := by
  constructor
  · rintro ⟨inputs, sub, noSelf, rfl, rfl⟩
    refine ⟨Finset.card_le_card Finset.sdiff_subset, ?_, ?_⟩
    · have := necessary member noSelf
      omega
    · exact Finset.card_le_card (Finset.sdiff_subset_sdiff sub (Finset.Subset.refl _))
  · rintro ⟨bd, cap, outside⟩
    rw [← Finset.card_erase_of_mem member] at cap
    obtain ⟨near, hn, cn⟩ := Finset.exists_subset_card_eq cap
    obtain ⟨far, hf, cf⟩ := Finset.exists_subset_card_eq outside
    have inPart : near ⊆ part := hn.trans (Finset.erase_subset _ _)
    have outPart : ∀ x ∈ far, x ∉ part :=
      fun x hx => (Finset.mem_sdiff.mp (hf hx)).2
    have disjoint : Disjoint near far :=
      Finset.disjoint_left.mpr fun x hx hy => outPart x hy (inPart hx)
    refine ⟨near ∪ far, Finset.union_subset (inPart.trans inside)
      (hf.trans Finset.sdiff_subset), ?_, ?_, ?_⟩
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.notMem_erase target part (hn h)
      · exact outPart target h member
    · rw [Finset.card_union_of_disjoint disjoint, cn, cf, Nat.sub_add_cancel bd]
    · have eq : (near ∪ far) \ part = far := by
        ext x
        rw [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h,hp⟩ => h.resolve_left (fun hn => hp (inPart hn)),
          fun h => ⟨Or.inr h, outPart x h⟩⟩
      rw [eq, cf]

/-- Lower bound for a part of width n and fixed recurrent indegree d. -/
def minimum (d n : ℕ) : ℕ := n * (d - (n - 1))

theorem part_bound (part : Finset V) (inputs : V → Finset V) (d : ℕ)
    (regular : ∀ x ∈ part, (inputs x).card = d) (noSelf : ∀ x ∈ part, x ∉ inputs x) :
    minimum d part.card ≤ ∑ x ∈ part, (inputs x \ part).card := by
  calc
    _ = ∑ _x ∈ part, (d - (part.card - 1)) := by simp [minimum]
    _ ≤ _ := Finset.sum_le_sum fun x hx => by
      rw [← regular x hx]
      exact necessary hx (noSelf x hx)

/-- For a partition each contact is counted at its unique target.
The inequality also holds with multiplicity for a collection of subsets. -/
theorem budget {H : Type*} (parts : Finset H) (cells : H → Finset V)
    (inputs : V → Finset V) (d : ℕ) (regular : ∀ x, (inputs x).card = d)
    (noSelf : ∀ x, x ∉ inputs x) :
    ∑ i ∈ parts, minimum d (cells i).card ≤
    ∑ i ∈ parts, ∑ x ∈ cells i, (inputs x \ cells i).card :=
  Finset.sum_le_sum fun i _ =>
    part_bound (cells i) inputs d (fun x _ => regular x) (fun x _ => noSelf x)

/-- For unequal splits count each width separately.
The seven entries use 1, 2, 3, 4, 6, 8 and 16 parts in that order. -/
theorem reference :
    [minimum 12 32, 2 * minimum 12 16, 2 * minimum 12 11 + minimum 12 10,
     4 * minimum 12 8, 2 * minimum 12 6 + 4 * minimum 12 5,
     8 * minimum 12 4, 16 * minimum 12 2] =
    [0, 0, 74, 160, 244, 288, 352] := by
  decide

/-- All 24 requested split and coupling combinations at width 240
pass the row capacity checks. A single part has only local inputs. -/
theorem wider :
    minimum 12 240 = 0 ∧
    ∀ h ∈ ([2, 3, 4, 6, 8, 16] : List ℕ), ∀ b ∈ ([0, 1, 3, 6] : List ℕ),
      let n := 240 / h
      h * n = 240 ∧ b ≤ 12 ∧ 12 - b ≤ n - 1 ∧ b ≤ n := by
  decide

end NERVA.Token.BridgeBudget
