module

public import Research.Conditioning.Timescales
public import Research.Conditioning.Explore

@[expose] public section

/-! LR-0087. Static comparator under repeated choice of a single
unchanging branch. Real event-time competition is not a maximizer
of these scores. The supply and rival assumptions are explicit. -/
namespace Research.Conditioning.Competition
open Timescales Branch LocalDynamics.Exploration Filter Topology

noncomputable section

def lead (bias gain s : ℝ) (n : ℕ) :=
  bias - gain*read (train ⟨0,0⟩ s n)

theorem repeated_lead (bias gain s : ℝ) (n : ℕ) :
    lead bias gain s n = bias - gain*rest s*(1-carry n) := by
  rw [lead,uniform_start]
  ring

theorem capture {bias gain s : ℝ} (signal : 0 ≤ s) (inhibit : 0 ≤ gain)
    (dominance : gain*rest s < bias) (n : ℕ) :
    0 < lead bias gain s n := by
  rw [repeated_lead]
  have positive : 0 ≤ carry n := by unfold carry; positivity
  linarith [mul_nonneg (mul_nonneg inhibit (residual_box signal).1.le) positive]

theorem eventual_release {bias gain s : ℝ} (possible : bias < gain*rest s) :
    ∀ᶠ n in atTop, lead bias gain s n < 0 := by
  have h := (asymptote ⟨0,0⟩ s).const_mul gain
  have e : bias < gain*rest s := possible
  filter_upwards [h.eventually (lt_mem_nhds e)] with n hn
  exact sub_neg.mpr hn

theorem release_iff {bias gain s : ℝ} (signal : 0 ≤ s) (nonneg : 0 ≤ gain) :
    (∃ n, lead bias gain s n < 0) ↔ bias < gain*rest s := by
  constructor
  · rintro ⟨n,h⟩
    rw [repeated_lead] at h
    have low : 0 ≤ carry n := by unfold carry; positivity
    linarith [mul_nonneg (mul_nonneg nonneg (residual_box signal).1.le) low]
  · exact fun h => (eventual_release h).exists

theorem no_release_at_limit {gain s : ℝ} (positive : 0 < gain) (signal : 0 ≤ s)
    (n : ℕ) : 0 < lead (gain*rest s) gain s n := by
  rw [repeated_lead]
  have low : 0 < carry n := by unfold carry; positivity
  linarith [mul_pos (mul_pos positive (residual_box signal).1) low]

theorem noise_margin {a b x y r : ℝ} (order : 2*r < a-b)
    (first : |x-a| ≤ r) (second : |y-b| ≤ r) : y < x := by
  linarith [(abs_le.mp first).1,(abs_le.mp second).2]

theorem waiting_instead :
    ∃ a b h : ℝ, 0 < a ∧ b < 0 ∧ a-h < b ∧ max (a-h) b < 0 :=
  ⟨1,-1,3,by norm_num⟩

theorem incentive_cancels (a b h : ℝ) : a-h < b-h ↔ a < b := by
  constructor <;> intro x <;> linarith

/-- One successful coverage route under a pointwise novelty advantage
large enough to survive bounded fluctuations. -/
theorem coverage_margin {A : Type*} [Fintype A] [DecidableEq A] (choose : ℕ → A)
    (base actual : ℕ → A → ℝ) (r : ℝ)
    (maximizes : ∀ n a, actual n a ≤ actual n (choose n))
    (noise : ∀ n a, |actual n a-base n a| ≤ r)
    (gap : ∀ n < Fintype.card A, ∀ a ∉ visited choose n, ∀ b ∈ visited choose n,
      2*r < base n a - base n b) :
    visited choose (Fintype.card A) = Finset.univ := by
  apply coverage_of_margin choose actual maximizes
  exact fun n hn a ha b hb => noise_margin (gap n hn a ha b hb) (noise n a) (noise n b)

end
end Research.Conditioning.Competition
