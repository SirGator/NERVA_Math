module

public import Research.Regulation.PatternSeparation
public import Research.Selectivity.ResponseHistory

@[expose] public section

/-! LR-0079. Static separation, survival and sequential recruitment
use distinct denominators and identity constraints. -/
namespace Research.Regulation.Identity

open AESM.GrowthEfficiency PatternSeparation Selectivity.ResponseHistory

theorem stable_capacity (s : Session) :
    2 * pairs s ≤ exclusiveCount s.dropout := by
  have a : robustA s ⊆ selectA s.dropout := Finset.inter_subset_right
  have b : robustB s ⊆ selectB s.dropout := Finset.inter_subset_right
  have := Finset.card_le_card a
  have := Finset.card_le_card b
  unfold pairs exclusiveCount
  omega

theorem robust_activity {s : Session} (success : 0 < pairs s) :
    bilateral s.dropout ∧ 0 < effective s.dropout := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (joint_iff s).mp success
  have both : bilateral s.dropout :=
    ⟨⟨a,(Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1⟩,
      ⟨b,(Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).2).1⟩⟩
  refine ⟨both,?_⟩
  have ex : 0 < exclusiveCount s.dropout := by have := stable_capacity s; omega
  have u := active_union both
  rw [ratio both]
  positivity

theorem robust_floor {s : Session} (success : 0 < pairs s) :
    ((2 * pairs s : ℕ):ℚ) / unionSize s.dropout ≤ effective s.dropout := by
  rw [ratio (robust_activity success).1]
  exact div_le_div_of_nonneg_right (by exact_mod_cast stable_capacity s) (by positivity)

/-- Perfect separation at every time, but the responses already
existed at baseline and therefore do not count as acquired. -/
theorem no_acquisition :
    ∃ p : Probe, effective p = 1 ∧ pairs ⟨p,p,p,p,p,p,p⟩ = 0 :=
  ⟨⟨{1},{2}⟩,(perfect _).mpr (by decide),by decide⟩

theorem silent_baseline_not_enough :
    ∃ s : Session, active s.prior = ∅ ∧ (newA s).Nonempty ∧ (newB s).Nonempty ∧
      effective s.trainedB = 1 ∧ effective s.dropout = 1 ∧ pairs s = 0 :=
  ⟨⟨⟨∅,∅⟩,⟨{1},∅⟩,⟨{1},∅⟩,⟨{1},{2}⟩,⟨{3},{4}⟩,⟨{3},{4}⟩,⟨{3},{4}⟩⟩,
    by decide,by decide,by decide,(perfect _).mpr (by decide),(perfect _).mpr (by decide),by decide⟩

def uninterrupted (s : Session) (middle : List Probe) :=
  robustA s ∩ survivors (newA s) middle

theorem loss_budget (s : Session) (middle : List Probe) :
    (robustA s).card ≤ (uninterrupted s middle).card + firstCount shared (newA s) middle +
      firstCount quiet (newA s) middle + firstCount reversed (newA s) middle := by
  have sub := (robust_subsets s).1
  have survived : survivors (newA s) middle ⊆ newA s :=
    fun i hi => ((survivor_iff _ _ i).mp hi).1
  have bound := Finset.card_le_card (Finset.union_subset sub survived)
  have eq := Finset.card_union_add_card_inter (robustA s) (survivors (newA s) middle)
  have balance := first_loss_balance (newA s) middle
  unfold uninterrupted
  omega

end Research.Regulation.Identity
