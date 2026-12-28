import NERVA.Dynamics.Decay

/-!
# Resource use during a local train of spikes

The analytical recovery in NERVA's ShortTermState is followed by emission.
The total mass bound holds for every sequence of utilization fractions,
including those that change through facilitation. It concerns a single
synapse before multiplication by the weight and postsynaptic integration.
-/

namespace NERVA.Dynamics.ReleaseRecovery

noncomputable section

/-- Resource immediately before emission following a gap of d microseconds. -/
def ready (r : ℝ) (d : ℕ) (τ : ℝ) : ℝ := decayTowards r 1 d τ

def emitted (r : ℝ) (d : ℕ) (τ u : ℝ) : ℝ := ready r d τ * u

def afterSpike (r : ℝ) (d : ℕ) (τ u : ℝ) : ℝ := ready r d τ - emitted r d τ u

theorem recover {r τ : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (hτ : 0 < τ) (d : ℕ) :
    r ≤ ready r d τ ∧ ready r d τ ≤ 1 := by
  obtain ⟨_, hu⟩ := hr
  have hp := decayFactor_pos d hτ
  have hm := decayFactor_le_one d hτ
  unfold ready decayTowards
  constructor
  · nlinarith
  · nlinarith

theorem bounds {r τ u : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hτ : 0 < τ) (d : ℕ) :
    emitted r d τ u ∈ Set.Icc (0:ℝ) 1 ∧ afterSpike r d τ u ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl, hh⟩ := recover hr hτ d
  have hp := hr.1.trans hl
  have h₀ : 0 ≤ emitted r d τ u := mul_nonneg hp hu.1
  have h₁ : emitted r d τ u ≤ ready r d τ := mul_le_of_le_one_right hp hu.2
  exact ⟨⟨h₀, h₁.trans hh⟩, sub_nonneg.mpr h₁, (sub_le_self _ h₀).trans hh⟩

/-- Upper bound on the amount supplied since the preceding spike. -/
theorem replenishment {r τ : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hτ : 0 < τ) (d : ℕ) : ready r d τ - r ≤ (d:ℝ) / τ := by
  have he : 1 - decayFactor d τ ≤ (d:ℝ) / τ := by
    have := Real.add_one_le_exp (-((d:ℝ)) / τ)
    unfold decayFactor
    rw [neg_div] at *
    linarith
  have h := mul_nonneg hr.1 (sub_nonneg.mpr (decayFactor_le_one d hτ))
  unfold ready decayTowards
  linarith

/-- Sum of releases starting with available fraction r. Pair entries contain
the gap since the preceding spike and the actual utilization at this spike.
An initially full synapse can include its first emission with zero gap. -/
def mass (τ : ℝ) : ℝ → List (ℕ × ℝ) → ℝ
  | _, [] => 0
  | r, (d,u) :: xs => emitted r d τ u + mass τ (afterSpike r d τ u) xs

/-- Remaining resource after the final emission. -/
def remaining (τ : ℝ) : ℝ → List (ℕ × ℝ) → ℝ
  | r, [] => r
  | r, (d,u) :: xs => remaining τ (afterSpike r d τ u) xs

/-- No double counting of recovered resources. The budget includes both
the amount spent in the train and what is left at its endpoint. -/
theorem budget {τ : ℝ} (hτ : 0 < τ) (xs : List (ℕ × ℝ))
    (hu : ∀ x ∈ xs, x.2 ∈ Set.Icc (0:ℝ) 1) {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    remaining τ r xs ∈ Set.Icc (0:ℝ) 1 ∧
    mass τ r xs + remaining τ r xs ≤ r + ((xs.map Prod.fst).sum:ℕ) / τ := by
  induction xs generalizing r with
  | nil => simpa [mass, remaining] using hr
  | cons x xs ih =>
    obtain ⟨d,u⟩ := x
    obtain ⟨hl, h⟩ := ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
      (bounds hr (hu (d,u) (by simp)) hτ d).2
    have hd := replenishment hr hτ d
    refine ⟨hl, ?_⟩
    simp only [mass, remaining, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    simp only [afterSpike] at h ⊢
    linarith

theorem mass_le {τ : ℝ} (hτ : 0 < τ) (xs : List (ℕ × ℝ))
    (hu : ∀ x ∈ xs, x.2 ∈ Set.Icc (0:ℝ) 1) {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    mass τ r xs ≤ r + ((xs.map Prod.fst).sum:ℕ) / τ := by
  obtain ⟨hs,hb⟩ := budget hτ xs hu hr
  exact (le_add_of_nonneg_right hs.1).trans hb

/-- The sensor experiment uses full utilization. Only the current gap
influences the strength of emissions after the first one. -/
theorem full (r τ : ℝ) (d : ℕ) :
    afterSpike r d τ 1 = 0 ∧ emitted 0 d τ 1 = 1 - decayFactor d τ := by
  simp [afterSpike, emitted, ready, decayTowards, sub_eq_add_neg, add_comm]

theorem gap {τ : ℝ} (hτ : 0 < τ) {s l : ℕ} (h : s ≤ l) :
    emitted 0 s τ 1 ≤ emitted 0 l τ 1 := by
  rw [(full 0 τ s).2, (full 0 τ l).2]
  exact sub_le_sub_left (decayFactor_antitone hτ h) _

/-- Splitting a gap with an extra spike adds exactly the product of the
two shorter recovered fractions. Thus shorter gaps weaken each emission
while the total release over a fixed interval need not decrease. -/
theorem split {τ : ℝ} (hτ : 0 < τ) (s l : ℕ) :
    emitted 0 s τ 1 + emitted 0 l τ 1 - emitted 0 (s+l) τ 1 =
      emitted 0 s τ 1 * emitted 0 l τ 1 := by
  rw [(full 0 τ s).2, (full 0 τ l).2, (full 0 τ (s+l)).2, decayFactor_add s l hτ]
  ring

end
end NERVA.Dynamics.ReleaseRecovery
