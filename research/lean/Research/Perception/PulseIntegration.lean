module

public import Research.Perception.RelayAdaptation
public import Research.Scaling.TemporalCapacity

@[expose] public section

/-! LR-0090-F. Two sampled arrivals in a scalar membrane comparison.
The first arrival leaves a retained contribution at the second sample.
Reset, recurrent inputs and threshold adaptation during the interval
are outside this comparison. -/
namespace Research.Perception.PulseIntegration

open RelayAdaptation

/-- Linear retention of the first input followed by the second input. -/
def drive (retention first second : ℝ) : ℝ := retention * first + second

theorem second_fires_iff (retention first second base fast inhibition : ℝ) :
    fires base fast (drive retention first second) inhibition ↔
      base + fast + inhibition ≤ retention * first + second := by
  rw [transfer_iff, drive]

/-- At one spatial location the aggregate retains pulse order exactly
through the difference in decay between the two arrivals. -/
theorem swap_difference (retention a b : ℝ) :
    drive retention a b - drive retention b a = (1 - retention) * (b - a) := by
  unfold drive
  ring

theorem no_leak_swap (a b : ℝ) : drive 1 a b = drive 1 b a := by
  simpa [sub_eq_zero] using swap_difference 1 a b

/-- A positive delay and relaxation time yield an order effect
when the two physical pulse amplitudes differ. -/
theorem delayed_order {spacing relaxation a b : ℝ}
    (delay : 0 < spacing) (decay : 0 < relaxation) (larger : a < b) :
    drive (Real.exp (-(spacing / relaxation))) b a <
      drive (Real.exp (-(spacing / relaxation))) a b := by
  apply sub_pos.mp
  rw [swap_difference]
  exact mul_pos
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos delay decay))))
    (sub_pos.mpr larger)

/-- The measured pulse budget retains time and the receptor's class,
but omits its spatial address. The class can encode colour and polarity. -/
def groupedPulses {Address Class : Type*} (group : Address → Class)
    (pulses : List (ℕ × Address)) : List (ℕ × Class) :=
  pulses.map fun pulse => (pulse.1, group pulse.2)

/-- Readdressing within a class preserves the budget including timing and
multiplicity. Physical delivery may sort the remapped pulses again. -/
theorem grouped_pulses_readdress {Address Class : Type*}
    (group : Address → Class) (destination : Address → Address)
    (withinClass : ∀ a, group (destination a) = group a)
    {original remapped : List (ℕ × Address)}
    (order : remapped.Perm (original.map fun pulse => (pulse.1, destination pulse.2))) :
    (groupedPulses group remapped).Perm (groupedPulses group original) := by
  have projected := order.map (fun pulse => (pulse.1, group pulse.2))
  simpa [groupedPulses, List.map_map, Function.comp_def, withinClass] using projected

/-- Class budgets can coincide even when a particular spatial site
receives two arrivals in one trial and none in the other. -/
theorem same_grouped_pulses_different_site :
    ∃ a b : List (ℕ × ℕ),
      groupedPulses (· % 6) a = groupedPulses (· % 6) b ∧
      a.countP (fun pulse => pulse.2 == 0) = 2 ∧
      b.countP (fun pulse => pulse.2 == 0) = 0 := by
  exact ⟨[(1, 0), (2, 0)], [(1, 6), (2, 6)], rfl, rfl, rfl⟩

/-- A positive first input makes the two second-sample decisions
equivalent to a half-open interval for the required retention. -/
theorem retention_band {first : ℝ} (positive : 0 < first)
    (own rival second base fast inhibition : ℝ) :
    (fires base fast (drive own first second) inhibition ∧
        ¬ fires base fast (drive rival first second) inhibition) ↔
      rival < (base + fast + inhibition - second) / first ∧
        (base + fast + inhibition - second) / first ≤ own := by
  rw [second_fires_iff, second_fires_iff, not_le, lt_div_iff₀ positive,
    div_le_iff₀ positive]
  constructor <;> rintro ⟨yes, no⟩ <;> constructor <;> linarith

/-- Unknown signed additive errors on the two second-sample drives. -/
def robustSplit (base fast inhibition own rival radius : ℝ) : Prop :=
  ∀ x y, -radius ≤ x → x ≤ radius → -radius ≤ y → y ≤ radius →
    fires base fast (own + x) inhibition ∧
      ¬ fires base fast (rival + y) inhibition

/-- The worst cases are opposing errors of maximal magnitude. Equality
can suffice for a spike and prevents a guarantee of silence. -/
theorem robust_split_iff (base fast inhibition own rival radius : ℝ)
    (nonneg : 0 ≤ radius) :
    robustSplit base fast inhibition own rival radius ↔
      base + fast + inhibition + radius ≤ own ∧
        rival + radius < base + fast + inhibition := by
  simp only [robustSplit, transfer_iff, not_le]
  constructor
  · intro test
    have extreme := test (-radius) radius le_rfl (by linarith) (by linarith) le_rfl
    exact ⟨by linarith [extreme.1], by linarith [extreme.2]⟩
  · rintro ⟨accept, reject⟩ x y xl _ _ yu
    exact ⟨by linarith, by linarith⟩

/-- Thresholded observations at two sampled pre-comparison potentials. -/
noncomputable def sampledCode (threshold first second : ℝ) :
    Scaling.TemporalCapacity.Raster 1 2 :=
  fun i => if i.2 = 0 then decide (threshold ≤ first) else decide (threshold ≤ second)

private theorem quiet_code {threshold first second : ℝ}
    (s1 : first < threshold) (s2 : second < threshold) :
    sampledCode threshold first second = fun _ => false := by
  funext i
  by_cases h : i.2 = 0
  · simp [sampledCode, h, not_le.mpr s1]
  · simp [sampledCode, h, not_le.mpr s2]

/-- Both sampled potentials can be positive in both trials while the
observation loses their strict order at both times. -/
theorem positive_trace_collision :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      0 < drive (1 / 2) a (1 / 8) ∧ drive (1 / 2) a (1 / 8) < drive (1 / 2) b (1 / 8) ∧
      sampledCode 1 a (drive (1 / 2) a (1 / 8)) =
        sampledCode 1 b (drive (1 / 2) b (1 / 8)) := by
  refine ⟨1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num [drive], by norm_num [drive], ?_⟩
  rw [quiet_code (by norm_num) (by norm_num [drive]),
    quiet_code (by norm_num) (by norm_num [drive])]

end Research.Perception.PulseIntegration
