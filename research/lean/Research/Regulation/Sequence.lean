module

public import Research.Regulation.Identity

@[expose] public section

/-! PS-03 to PS-05. Port intersection during one pulse and order
sensitivity across two pulses are separate observations. A third
contrast can reuse cells already selective for the first two. -/
namespace Research.Regulation.Sequence

open AESM.GrowthEfficiency PatternSeparation

theorem input_overlap (p : Probe) (x : p.a.card = 32) (y : p.b.card = 32) :
    unionSize p = 64 - common p ∧ exclusiveCount p = 64 - 2*common p := by
  obtain ⟨u,i⟩ := union_split p
  unfold mass at i
  omega

theorem identical_drives {X : Type*} (run : X → X → Finset ℕ) {x y : X}
    (same : x = y) : effective ⟨run x y, run y x⟩ = 0 := by
  subst y
  by_cases b : bilateral ⟨run x x,run x x⟩
  · rw [ratio b]; simp [exclusiveCount,selectA,selectB]
  · simp [effective,b]

theorem saturation_limit {p : Probe} (b : bilateral p) {n : ℕ} (slots : unionSize p ≤ n)
    (manyA : 9*n ≤ 10*p.a.card) (manyB : 9*n ≤ 10*p.b.card) :
    effective p ≤ 1/5 := by
  have hn : 0 < (n:ℚ) := by exact_mod_cast (active_union b).trans_le slots
  apply (density_ceiling b slots).trans
  rw [sub_le_comm,le_div_iff₀ hn]
  have hi : 18 * (n:ℚ) ≤ 10 * mass p := by
    exact_mod_cast (show 18*n ≤ 10 * mass p by unfold mass; omega)
  linarith

def afterA (s : Session) (endAB : Probe) := robustA s ∩ selectA endAB
def afterB (s : Session) (endAB : Probe) := robustB s ∩ selectB endAB
def newC (prior final : Probe) := selectA final \ active prior

def triple (s : Session) (endAB prior final : Probe) :=
  (afterA s endAB).Nonempty ∧ (afterB s endAB).Nonempty ∧ (newC prior final).Nonempty

theorem triple_requires_joint {s : Session} {e c d : Probe} (all : triple s e c d) :
    0 < pairs s := by
  exact (joint_iff s).mpr ⟨all.1.mono Finset.inter_subset_left,
    all.2.1.mono Finset.inter_subset_left⟩

theorem reused_third :
    ∃ (s : Session) (e c d : Probe), triple s e c d ∧
      newC c d = afterA s e ∧ (afterA s e ∪ afterB s e ∪ newC c d).card = 2 := by
  let ab : Probe := ⟨{0},{1}⟩
  let a : Probe := ⟨{0},∅⟩
  let o : Probe := ⟨∅,∅⟩
  refine ⟨⟨o,a,a,ab,ab,ab,ab⟩,ab,o,a,?_⟩
  unfold triple
  unfold ab a o
  decide

theorem distinct_third {s : Session} {e c d : Probe} (all : triple s e c d)
    (fresh : (newC c d \ (afterA s e ∪ afterB s e)).Nonempty) :
    3 ≤ (afterA s e ∪ afterB s e ∪ newC c d).card := by
  have dis : Disjoint (afterA s e) (afterB s e) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).2).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).2).1
  have pos := Finset.card_pos.mpr fresh
  have u := Finset.card_sdiff_add_card (newC c d) (afterA s e ∪ afterB s e)
  rw [Finset.union_comm (newC c d),Finset.card_union_of_disjoint dis] at u
  have a := Finset.card_pos.mpr all.1
  have b := Finset.card_pos.mpr all.2.1
  omega

end Research.Regulation.Sequence
