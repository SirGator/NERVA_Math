module

public import Research.AESM.DynamicGeometry

@[expose] public section

/-! LR-0077. An epoch retires live contacts, then inserts fresh identities.
A capacity limit concerns the final incidence at the affected cell. -/
namespace Research.AESM.StructuralPlasticity

open DynamicGeometry

def renew (old retired born : Finset ℕ) := (old \ retired) ∪ born

theorem turnover {old retired born : Finset ℕ} (live : retired ⊆ old)
    (fresh : Disjoint old born) :
    (renew old retired born).card + retired.card = old.card + born.card := by
  have h : Disjoint (old \ retired) born := fresh.mono_left Finset.sdiff_subset
  rw [renew,Finset.card_union_of_disjoint h]
  have := Finset.card_sdiff_add_card_eq_card live
  omega

theorem local_capacity {old retired born : Finset ℕ} {cap : ℕ}
    (live : retired ⊆ old) (fresh : Disjoint old born) :
    (renew old retired born).card ≤ cap ↔ old.card + born.card ≤ cap + retired.card := by
  have := turnover live fresh
  omega

def incoming (dst : ℕ → ℕ) (v : ℕ) (contacts : Finset ℕ) :=
  contacts.filter (fun e => dst e = v)

theorem local_turnover (dst : ℕ → ℕ) (v : ℕ) (old retired born : Finset ℕ) :
    incoming dst v (renew old retired born) =
      renew (incoming dst v old) (incoming dst v retired) (incoming dst v born) := by
  ext e
  simp [renew,incoming]
  tauto

theorem valid_after (g : Graph) (ok : Valid g) (retired born : Finset ℕ)
    (legal : ∀ e ∈ born, g.src e ∈ g.cells ∧ g.dst e ∈ g.cells ∧ 0 < g.delay e) :
    Valid {g with links := renew g.links retired born} := by
  intro e he
  rcases Finset.mem_union.mp he with h|h
  · exact ok e (Finset.mem_sdiff.mp h).1
  · exact legal e h

theorem identical_count :
    ∃ old retired born : Finset ℕ, retired ⊆ old ∧ Disjoint old born ∧
      (renew old retired born).card = old.card ∧
      old.Nonempty ∧ Disjoint old (renew old retired born) :=
  ⟨{0},{0},{1},by decide⟩

end Research.AESM.StructuralPlasticity
