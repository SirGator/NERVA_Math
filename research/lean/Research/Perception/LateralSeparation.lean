module

public import Research.Regulation.Inhibition

@[expose] public section

/-! LR-0090-A. A comparison of response sets, including newly recruited
cells. The shares are computed offline, never used to adjust the cells. -/
namespace Research.Perception.LateralSeparation

open AESM.GrowthEfficiency Regulation.PatternSeparation Regulation.Inhibition

def lost (s t : Finset ℕ) := (s \ t).card
def both (p : Probe) := p.a ∩ p.b

theorem turnover (s t : Finset ℕ) :
    t.card + lost s t = s.card + lost t s := by
  have h := Finset.card_sdiff_add_card s t
  have k := Finset.card_sdiff_add_card t s
  rw [Finset.union_comm] at k
  unfold lost
  omega

variable {p q : Probe}

def improvements (p q : Probe) :=
  common p * lost (active q) (active p) + unionSize p * lost (both p) (both q)

def impairments (p q : Probe) :=
  common p * lost (active p) (active q) + unionSize p * lost (both q) (both p)

/-- The weighted change balance is exact. Terms count entry to or exit
from the union and the intersection, not necessarily different cells. -/
theorem turnover_balance (p q : Probe) :
    improvements p q + common q * unionSize p =
      impairments p q + common p * unionSize q := by
  have hu : unionSize q + lost (active p) (active q) =
      unionSize p + lost (active q) (active p) := turnover _ _
  have hc : common q + lost (both p) (both q) =
      common p + lost (both q) (both p) := turnover _ _
  have h := congrArg (common p * ·) hu
  have k := congrArg (unionSize p * ·) hc
  unfold improvements impairments
  simp only [Nat.mul_add] at h k
  rw [Nat.mul_comm (unionSize p) (common q), Nat.mul_comm (unionSize p) (common p)] at k
  omega

/-- Extends the thinning test to arbitrary gain and loss of responders. -/
theorem turnover_iff (live : bilateral p) (remain : bilateral q) :
    effective p < effective q ↔ impairments p q < improvements p q := by
  rw [gain_iff live remain]
  have := turnover_balance p q
  omega

theorem thinning_agrees (live : bilateral p) (remain : bilateral q) (sub : Thins p q) :
    impairments p q < improvements p q ↔
      common p * (unionSize p - unionSize q) < (common p - common q) * unionSize p :=
  (turnover_iff live remain).symm.trans (thinning_rule live remain sub)

theorem no_gain_if_silent (silent : ¬ bilateral q) : effective q ≤ effective p := by
  simpa [effective,silent] using (unit_interval p).1

theorem once_silent (silent : ¬ bilateral p) :
    effective p < effective q ↔ bilateral q ∧ 0 < exclusiveCount q := by
  have hz : effective p = 0 := by simp [effective,silent]
  rw [hz]
  by_cases live : bilateral q
  · have hu : (0:ℚ) < unionSize q := by exact_mod_cast active_union live
    rw [ratio live, lt_div_iff₀ hu, zero_mul, and_iff_right live]
    exact_mod_cast Iff.rfl
  · simp [effective,live]

theorem gain_by_recruitment :
    ∃ p q : Probe, bilateral p ∧ bilateral q ∧ both p = both q ∧
      ¬ Thins p q ∧ effective p < effective q := by
  refine ⟨⟨{0},{0}⟩,⟨{0,1},{0,2}⟩,by decide,by decide,by decide,?_,?_⟩
  · unfold Thins
    decide
  · rw [turnover_iff (by decide) (by decide)]
    decide

/-- Better separation is compatible with losing all of A's original
exclusive cells, even if inhibition only removes activity. -/
theorem gain_despite_loss :
    ∃ p q : Probe, bilateral p ∧ Thins p q ∧ (selectA p).Nonempty ∧
      Disjoint (selectA p) q.a ∧ effective p < effective q ∧ effective q = 1 := by
  refine ⟨⟨{0,1},{1,2}⟩,⟨{1},{2}⟩,by decide,?_,by decide,by decide,?_,?_⟩
  · unfold Thins
    decide
  · rw [turnover_iff (by decide) (by decide)]
    decide
  · exact (perfect _).mpr (by decide)

/-- Even the maximal separation score can coexist with complete reversal
of response identity when the probe changes. -/
theorem swapped_codes :
    ∃ p q : Probe, bilateral p ∧ q.a = p.b ∧ q.b = p.a ∧
      effective p = 1 ∧ effective q = 1 ∧ Disjoint p.a q.a ∧ Disjoint p.b q.b := by
  exact ⟨⟨{0},{1}⟩,⟨{1},{0}⟩,by decide,rfl,rfl,
    (perfect _).mpr (by decide),(perfect _).mpr (by decide),by decide,by decide⟩

end Research.Perception.LateralSeparation
