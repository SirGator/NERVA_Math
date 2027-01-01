module

public import Research.LocalDynamics.DelayedSensor

@[expose] public section

/-! E-27 compares sensor traces with different external delays after all
candidate delays have elapsed. The remaining sensor terms are held fixed. -/
namespace Research.LocalDynamics.DelayAmbiguity

/-- At time `time`, the external source enters from `delay` steps earlier.
The comparison uses only times at which that source index is defined. -/
noncomputable def delayedReading (source : ℕ → ℝ) (coupling : ℝ)
    (error : ℕ → ℝ) (action : ℕ → Bool) (delay time : ℕ) : ℝ :=
  DelayedSensor.reading (source (time - delay)) coupling (error time) (action time)

abbrev ObservedTime := {time : ℕ // 3 ≤ time}

noncomputable def trace (source : ℕ → ℝ) (coupling : ℝ)
    (error : ℕ → ℝ) (action : ℕ → Bool) (delay : ℕ) (time : ObservedTime) : ℝ :=
  delayedReading source coupling error action delay time

/-- Delays one and three consult source indices two steps apart at every
observed time, giving the same reading on a period-two source. -/
theorem periodic_two_readings_eq {source : ℕ → ℝ} (periodic : Function.Periodic source 2)
    (coupling : ℝ) (error : ℕ → ℝ) (action : ℕ → Bool) {time : ℕ} (ht : 3 ≤ time) :
    delayedReading source coupling error action 1 time =
      delayedReading source coupling error action 3 time := by
  have index : time - 1 = (time - 3) + 2 := by omega
  unfold delayedReading
  rw [index, periodic (time - 3)]

theorem periodic_two_traces_eq {source : ℕ → ℝ} (periodic : Function.Periodic source 2)
    (coupling : ℝ) (error : ℕ → ℝ) (action : ℕ → Bool) :
    trace source coupling error action 1 = trace source coupling error action 3 := by
  funext time
  exact periodic_two_readings_eq periodic coupling error action time.property

theorem decoder_outputs_equal {Result : Type*} {source : ℕ → ℝ}
    (periodic : Function.Periodic source 2) (coupling : ℝ) (error : ℕ → ℝ) (action : ℕ → Bool)
    (decode : (ObservedTime → ℝ) → Result) :
    decode (trace source coupling error action 1) = decode (trace source coupling error action 3) :=
  congrArg decode (periodic_two_traces_eq periodic coupling error action)

/-- Allowing an undecided decoder output does not permit a correct definite
output for both delays. -/
theorem no_decoding_both_delays {source : ℕ → ℝ} (periodic : Function.Periodic source 2)
    (coupling : ℝ) (error : ℕ → ℝ) (action : ℕ → Bool)
    (decode : (ObservedTime → ℝ) → Option ℕ) :
    ¬ (decode (trace source coupling error action 1) = some 1 ∧
       decode (trace source coupling error action 3) = some 3) := by
  rintro ⟨one, three⟩
  have same := decoder_outputs_equal periodic coupling error action decode
  have impossible : (1 : ℕ) = 3 := Option.some.inj (one.symm.trans (same.trans three))
  omega

/-- The matching odd delays can still differ from the even delay whenever
the middle source value differs from the two equal endpoint values. -/
theorem middle_delay_distinguishable {source : ℕ → ℝ} {n : ℕ}
    (endpoints : source (n + 2) = source n) (middle : source n ≠ source (n + 1))
    (coupling : ℝ) (error : ℕ → ℝ) (action : ℕ → Bool) :
    delayedReading source coupling error action 2 (n + 3) ≠
      delayedReading source coupling error action 1 (n + 3) ∧
    delayedReading source coupling error action 2 (n + 3) ≠
      delayedReading source coupling error action 3 (n + 3) := by
  have cancel :
      Function.Injective (fun s => DelayedSensor.reading s coupling (error (n + 3)) (action (n + 3))) := by
    intro x y equal
    unfold DelayedSensor.reading at equal
    exact add_right_cancel (add_right_cancel equal)
  have one : n + 3 - 1 = n + 2 := by omega
  have two : n + 3 - 2 = n + 1 := by omega
  have three : n + 3 - 3 = n := by omega
  unfold delayedReading
  rw [one, two, three, endpoints]
  exact ⟨fun same => middle (cancel same).symm, fun same => middle (cancel same).symm⟩

end Research.LocalDynamics.DelayAmbiguity
