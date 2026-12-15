module

public import Research.Regulation.PatternSeparation
public import Research.Selectivity.LocalCompetition

@[expose] public section

/-! LR-0079. Suppression as a comparison of observed sets. Recurrent
effects can violate the subset hypothesis and must be checked separately. -/
namespace Research.Regulation.Inhibition

open AESM.GrowthEfficiency PatternSeparation Selectivity.LocalCompetition

def Thins (p q : Probe) := q.a ⊆ p.a ∧ q.b ⊆ p.b

theorem thinning_rule {p q : Probe} (bp : bilateral p) (bq : bilateral q)
    (sub : Thins p q) :
    effective p < effective q ↔
      common p * (unionSize p - unionSize q) < (common p - common q) * unionSize p := by
  have hc : common q ≤ common p := Finset.card_le_card (Finset.inter_subset_inter sub.1 sub.2)
  have hu : unionSize q ≤ unionSize p :=
    Finset.card_le_card (Finset.union_subset_union sub.1 sub.2)
  have first := congrArg (fun x => common p * x) (Nat.sub_add_cancel hu)
  have second := congrArg (fun x => x * unionSize p) (Nat.sub_add_cancel hc)
  simp only [Nat.mul_add,Nat.add_mul] at first second
  rw [gain_iff bp bq]
  omega

theorem exclusive_loss {p q : Probe} (bp : bilateral p)
    (sub : Thins p q) (same : common p = common q) : effective q ≤ effective p := by
  by_cases bq : bilateral q
  · rw [← not_lt,thinning_rule bp bq sub,same]
    simp
  · simpa [effective,bq] using (unit_interval p).1

theorem shared_loss {p q : Probe} (bp : bilateral p) (bq : bilateral q)
    (sub : Thins p q) (drop : common q < common p)
    (small : unionSize p - unionSize q ≤ common p - common q)
    (distinct : 0 < exclusiveCount p) : effective p < effective q := by
  have lt : common p < unionSize p := by have := (union_split p).1; omega
  rw [thinning_rule bp bq sub]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ small)
  rw [Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left lt (Nat.sub_pos_of_lt drop)

/-- An inhibitory current h is scaled locally by a positive susceptibility.
No label is used for online adjustment. -/
theorem common_drive {a b c d θ α β : ℝ} (pa : 0 < α) (pb : 0 < β) :
    (∃ h : ℝ, 0 ≤ h ∧ selective (a-α*h) (b-α*h) θ ∧ selective (c-β*h) (d-β*h) θ) ↔
      0 ≤ min ((a-θ)/α) ((c-θ)/β) ∧
        max ((b-θ)/α) ((d-θ)/β) < min ((a-θ)/α) ((c-θ)/β) := by
  simp only [margins,← le_div_iff₀' pa,← le_div_iff₀' pb,
    ← div_lt_iff₀' pa,← div_lt_iff₀' pb]
  constructor
  · rintro ⟨h,pos,⟨u,v⟩,s,t⟩
    exact ⟨pos.trans (le_min u s),(max_lt v t).trans_le (le_min u s)⟩
  · rintro ⟨lo,hi⟩
    exact ⟨_,lo,⟨min_le_left ..,(max_lt_iff.mp hi).1⟩,min_le_right ..,(max_lt_iff.mp hi).2⟩

/-- Two preferred responses of strength two and a shared response of
strength one. Each unit of inhibition raises the required drive by one. -/
def exampleProbe (h : ℕ) : Probe :=
  ⟨(Finset.range 3).filter fun i => h + 1 ≤ if i = 0 then 2 else if i = 2 then 1 else 0,
   (Finset.range 3).filter fun i => h + 1 ≤ if i = 1 then 2 else if i = 2 then 1 else 0⟩

theorem intermediate_peak :
    effective (exampleProbe 0) < effective (exampleProbe 1) ∧
    effective (exampleProbe 2) < effective (exampleProbe 1) := by
  refine ⟨(gain_iff (by decide) (by decide)).mpr (by decide), ?_⟩
  rw [(perfect (exampleProbe 1)).mpr (by decide)]
  simp [effective,show ¬ bilateral (exampleProbe 2) by decide]

end Research.Regulation.Inhibition
