module

public import Research.Scaling.CapacityAudit
public import Research.Temporal.Integration

@[expose] public section

/-! Two addressed first arrivals with signed integer timestamps. The class
labels belong to an external observer. The passive cell has equal pulse
amplitudes, zero initial drive, and no other arrivals. -/
namespace Research.ActionChoice.PairedTiming

open Research.Scaling.CapacityAudit (decodes decoder_iff)
open Research.Temporal.Integration (potential shorter_gap)

/-- A train-wide shift cancels. Fixed path delays enter through their difference. -/
theorem relative_delay (first second shift firstDelay secondDelay : ℤ) :
    (second + shift + secondDelay) - (first + shift + firstDelay) =
      (second - first) + (secondDelay - firstDelay) := by omega

def gaps (nominal firstRadius secondRadius : ℤ) : Set ℤ :=
  {observed | ∃ e₁ e₂ : ℤ, -firstRadius ≤ e₁ ∧ e₁ ≤ firstRadius ∧
    -secondRadius ≤ e₂ ∧ e₂ ≤ secondRadius ∧ observed = nominal + e₂ - e₁}

/-- Every integer between the endpoints is attainable with independent errors. -/
theorem gap_mem_iff {nominal firstRadius secondRadius observed : ℤ}
    (firstNonneg : 0 ≤ firstRadius) (secondNonneg : 0 ≤ secondRadius) :
    observed ∈ gaps nominal firstRadius secondRadius ↔
      nominal - (firstRadius + secondRadius) ≤ observed ∧
      observed ≤ nominal + (firstRadius + secondRadius) := by
  change (∃ e₁ e₂ : ℤ, -firstRadius ≤ e₁ ∧ e₁ ≤ firstRadius ∧
    -secondRadius ≤ e₂ ∧ e₂ ≤ secondRadius ∧ observed = nominal + e₂ - e₁) ↔ _
  constructor
  · rintro ⟨e₁, e₂, h₁, h₂, h₃, h₄, eq⟩
    omega
  · rintro ⟨lower, upper⟩
    let e₁ := max (-firstRadius) (nominal - observed - secondRadius)
    have a : -firstRadius ≤ e₁ := le_max_left _ _
    have b : nominal - observed - secondRadius ≤ e₁ := le_max_right _ _
    have c : e₁ ≤ firstRadius := max_le (by omega) (by omega)
    have d : e₁ ≤ nominal - observed + secondRadius := max_le (by omega) (by omega)
    exact ⟨e₁, observed - nominal + e₁, a, c, by omega, by omega, by omega⟩

/-- A classifier that receives just the signed gap is robust exactly when the
two closed reachable intervals are disjoint. -/
theorem ordered_gap_decoder_iff {short long firstRadius secondRadius : ℤ}
    (order : short ≤ long) (firstNonneg : 0 ≤ firstRadius)
    (secondNonneg : 0 ≤ secondRadius) :
    (∃ read, decodes (fun b : Bool => gaps (if b then long else short)
      firstRadius secondRadius) id read) ↔
    short + (firstRadius + secondRadius) < long - (firstRadius + secondRadius) := by
  rw [decoder_iff]
  constructor
  · intro separated
    by_contra! overlap
    let witness := long - (firstRadius + secondRadius)
    have near : witness ∈ gaps short firstRadius secondRadius :=
      (gap_mem_iff firstNonneg secondNonneg).mpr ⟨by dsimp [witness]; omega, overlap⟩
    have far : witness ∈ gaps long firstRadius secondRadius :=
      (gap_mem_iff firstNonneg secondNonneg).mpr ⟨le_rfl, by dsimp [witness]; omega⟩
    exact Bool.false_ne_true (separated false true witness near far)
  · intro separation x y observed hx hy
    have near := (gap_mem_iff firstNonneg secondNonneg).mp hx
    have far := (gap_mem_iff firstNonneg secondNonneg).mp hy
    cases x <;> cases y <;> simp_all <;> omega

/-- Delaying the first path by the nominal short gap centers its class at
zero. The magnitude suffices under the same disjointness condition. -/
theorem centered_separation {short long firstRadius secondRadius near far : ℤ}
    (firstNonneg : 0 ≤ firstRadius) (secondNonneg : 0 ≤ secondRadius)
    (separation : short + (firstRadius + secondRadius) < long - (firstRadius + secondRadius))
    (nearSeen : near ∈ gaps short firstRadius secondRadius)
    (farSeen : far ∈ gaps long firstRadius secondRadius) :
    |near - short| ≤ firstRadius + secondRadius ∧
      firstRadius + secondRadius < |far - short| := by
  obtain ⟨nearLow, nearHigh⟩ := (gap_mem_iff firstNonneg secondNonneg).mp nearSeen
  obtain ⟨farLow, _⟩ := (gap_mem_iff firstNonneg secondNonneg).mp farSeen
  exact ⟨abs_le.mpr ⟨by omega, by omega⟩, by rw [abs_of_nonneg (by omega)]; omega⟩

/-- A passive cell can distinguish separated gap magnitudes with one
threshold, while an isolated equal-amplitude pulse stays below it. -/
theorem passive_coincidence_separator {dose τ close distant : ℝ}
    (exc : 0 < dose) (decay : 0 < τ) (separation : close < distant) :
    ∃ threshold : ℝ, dose < threshold ∧
      (∀ gap ≤ close, threshold < potential dose dose gap τ) ∧
      (∀ gap, distant ≤ gap → potential dose dose gap τ < threshold) := by
  let probe := (close + distant) / 2
  have afterClose : close < probe := by dsimp [probe]; linarith
  have beforeDistant : probe < distant := by dsimp [probe]; linarith
  refine ⟨potential dose dose probe τ, ?_, ?_, ?_⟩
  · unfold potential
    exact lt_add_of_pos_left _ (mul_pos exc (Real.exp_pos _))
  · intro gap bound
    exact shorter_gap exc decay (bound.trans_lt afterClose)
  · intro gap bound
    exact shorter_gap exc decay (beforeDistant.trans_le bound)

def pairDistance (a b : ℤ × ℤ) : ℤ := |a.1 - b.1| + |a.2 - b.2|

end Research.ActionChoice.PairedTiming
