module

public import Research.AESM.WiringEconomy
public import Research.Temporal.Acquisition

@[expose] public section

/-! LR-0077. Offline, identity-preserving quantification of robust
recruitment. No count or ratio is available to the local rule. -/
namespace Research.AESM.GrowthEfficiency

structure Probe where
  a : Finset ℕ
  b : Finset ℕ

def active (p : Probe) := p.a ∪ p.b
def selectA (p : Probe) := p.a \ p.b
def selectB (p : Probe) := p.b \ p.a

structure Session where
  prior : Probe
  trainedA : Probe
  beforeB : Probe
  trainedB : Probe
  rest : Probe
  interference : Probe
  dropout : Probe

open Research.Temporal.Acquisition

def newA (s : Session) :=
  acquired (active s.prior) (selectA s.trainedA ∩ selectA s.beforeB)

def newB (s : Session) :=
  acquired (active s.prior ∪ active s.trainedA ∪ active s.beforeB) (selectB s.trainedB)

def robustA (s : Session) :=
  newA s ∩ selectA s.trainedB ∩ selectA s.rest ∩ selectA s.interference ∩ selectA s.dropout

def robustB (s : Session) :=
  newB s ∩ selectB s.rest ∩ selectB s.interference ∩ selectB s.dropout

def pairs (s : Session) := min (robustA s).card (robustB s).card

theorem new_disjoint (s : Session) : Disjoint (newA s) (newB s) := by
  rw [Finset.disjoint_left]
  intro i ha hb
  have one := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
  exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union.mpr
    (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp one).1))))

theorem robust_subsets (s : Session) :
    robustA s ⊆ newA s ∧ robustB s ⊆ newB s := by
  constructor <;> intro i h <;> simp only [robustA,robustB,Finset.mem_inter] at h <;> tauto

theorem joint_iff (s : Session) :
    0 < pairs s ↔ (robustA s).Nonempty ∧ (robustB s).Nonempty := by
  simp [pairs,lt_min_iff,Finset.card_pos]

theorem recruitment_budget (s : Session) {tested : Finset ℕ}
    (a : newA s ⊆ tested) (b : newB s ⊆ tested) : 2 * pairs s ≤ tested.card := by
  obtain ⟨ra,rb⟩ := robust_subsets s
  have dis := (new_disjoint s).mono ra rb
  have h := Finset.card_le_card (Finset.union_subset (ra.trans a) (rb.trans b))
  rw [Finset.card_union_of_disjoint dis] at h
  unfold pairs
  omega

theorem marginal_gain {u m δu δm : ℝ} (mass : 0 < m) (after : 0 < m+δm) :
    u/m < (u+δu)/(m+δm) ↔ u*δm < δu*m := by
  rw [WiringEconomy.break_even mass after]
  constructor <;> intro h <;> linarith

theorem demand_not_spent :
    ∃ a b totalA totalB paidA paidB : ℕ, 0 < paidA ∧ 0 < paidB ∧ paidA ≤ totalA ∧
      paidB ≤ totalB ∧ (a:ℝ)/totalA < (b:ℝ)/totalB ∧ (b:ℝ)/paidB < (a:ℝ)/paidA :=
  ⟨1,2,4,4,1,4,by norm_num⟩

end Research.AESM.GrowthEfficiency
