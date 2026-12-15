module

public import Research.Temporal.Acquisition

@[expose] public section

/-! LR-0080. A response feature is either a cell ID or a cell/bin ID.
The candidate pool used to define exclusivity is explicit and can
contain items whose first presentation is still to come. -/
namespace Research.Ladder.Exclusivity

abbrev Features := Finset ℕ
abbrev Responses := ℕ → Features

structure Trial where
  clean : Responses
  dropout : Responses

def exclusive (pool : Finset ℕ) (p : Responses) (i : ℕ) : Features :=
  p i \ (pool.erase i).biUnion p

def robust (pool : Finset ℕ) (p : Trial) (i : ℕ) : Features :=
  exclusive pool p.clean i ∩ exclusive pool p.dropout i

def baseline (prior : Trial) (i : ℕ) := prior.clean i ∪ prior.dropout i

def gain (pool : Finset ℕ) (prior now : Trial) (i : ℕ) :=
  Temporal.Acquisition.acquired (baseline prior i) (robust pool now i)

theorem exclusive_iff (pool : Finset ℕ) (p : Responses) (i x : ℕ) :
    x ∈ exclusive pool p i ↔ x ∈ p i ∧ ∀ j ∈ pool, j ≠ i → x ∉ p j := by
  simp [exclusive]
  grind

theorem rivals {pool : Finset ℕ} (p : Responses) {i j : ℕ} (other : j ∈ pool)
    (diff : i ≠ j) : Disjoint (exclusive pool p i) (exclusive pool p j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact ((exclusive_iff ..).mp hx).2 j other diff.symm ((exclusive_iff ..).mp hy).1

theorem add_rivals {p q : Finset ℕ} (sub : p ⊆ q) (r : Responses) (i : ℕ) :
    exclusive q r i ⊆ exclusive p r i := by
  intro x hx
  obtain ⟨hit,avoid⟩ := (exclusive_iff ..).mp hx
  exact (exclusive_iff ..).mpr ⟨hit,fun j h => avoid j (sub h)⟩

theorem harder_gain {p q : Finset ℕ} (sub : p ⊆ q) (prior now : Trial) (i : ℕ) :
    gain q prior now i ⊆ gain p prior now i := by
  intro x hx
  obtain ⟨both,off⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨Finset.inter_subset_inter (add_rivals sub _ _)
    (add_rivals sub _ _) both,off⟩

theorem gain_iff (pool : Finset ℕ) (prior now : Trial) (i x : ℕ) :
    x ∈ gain pool prior now i ↔ x ∈ exclusive pool now.clean i ∧
      x ∈ exclusive pool now.dropout i ∧ x ∉ prior.clean i ∧ x ∉ prior.dropout i := by
  simp [gain,Temporal.Acquisition.acquired,robust,baseline,and_assoc]

theorem unchanged (pool : Finset ℕ) (t : Trial) (i : ℕ) : gain pool t t i = ∅ := by
  ext x
  simp only [gain_iff,exclusive_iff,Finset.notMem_empty]
  tauto

theorem no_common_witness :
    ∃ (x y : Features), x.Nonempty ∧ y.Nonempty ∧ x.card = y.card ∧ x ∩ y = ∅ :=
  ⟨{1},{2},by decide⟩

/-- Previous silence is demanded for this item only. -/
theorem reuse :
    ∃ prior now : Trial, 0 ∈ prior.clean 1 ∧ 0 ∈ gain {0,1} prior now 0 := by
  let r : Responses := fun i => if i = 1 then {0} else ∅
  let s : Responses := fun i => if i = 0 then {0} else ∅
  exact ⟨⟨r,r⟩,⟨s,s⟩,by unfold s r; decide⟩

theorem feature_budget (pool : Finset ℕ) (p : Trial) (kept : Responses)
    (current : ∀ i ∈ pool, kept i ⊆ robust pool p i) {space : Features}
    (bounded : ∀ i ∈ pool, kept i ⊆ space) :
    ∑ i ∈ pool, (kept i).card ≤ space.card := by
  have separate : (↑pool : Set ℕ).PairwiseDisjoint kept := by
    intro i hi j hj diff
    exact (rivals p.clean hj diff).mono
      ((current i hi).trans Finset.inter_subset_left)
      ((current j hj).trans Finset.inter_subset_left)
  rw [← Finset.card_biUnion separate]
  exact Finset.card_le_card (fun x hx => by
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hx
    exact bounded i hi h)

theorem simultaneous_limit (pool : Finset ℕ) (p : Trial) (kept : Responses)
    (current : ∀ i ∈ pool, kept i ⊆ robust pool p i) {space : Features}
    (bounded : ∀ i ∈ pool, kept i ⊆ space) {m : ℕ} (quota : ∀ i ∈ pool, m ≤ (kept i).card) :
    pool.card * m ≤ space.card := by
  have total := (Finset.sum_le_sum quota).trans (feature_budget pool p kept current bounded)
  simpa using total

end Research.Ladder.Exclusivity
