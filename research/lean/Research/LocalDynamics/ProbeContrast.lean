module

public import Research.LocalDynamics.DelayedSensor

@[expose] public section

namespace Research.LocalDynamics.ProbeContrast

open ExternalValidation (indicator)
open DelayedSensor (classifyReading reading reading_complete reading_sound)

def quiet (base error : ℝ) : ℝ :=
  base + error

noncomputable def probe (base coupling error : ℝ) (signal echo : Bool) : ℝ :=
  base + reading (indicator signal) coupling error echo

noncomputable def classifyPair (quietValue probeValue low high epsilon : ℝ) (echo : Bool) :
    Option Bool :=
  classifyReading (probeValue - quietValue) low high (2 * epsilon) echo

/-- Subtracting a quiet reading with the same base leaves the stimulus,
the echo and the difference of the two measurement errors. -/
theorem contrast_eq (base coupling quietError probeError : ℝ) (signal echo : Bool) :
    probe base coupling probeError signal echo - quiet base quietError =
      reading (indicator signal) coupling (probeError - quietError) echo := by
  unfold probe quiet reading
  ring

private theorem contrast_error {quietError probeError epsilon : ℝ}
    (hquiet : |quietError| ≤ epsilon) (hprobe : |probeError| ≤ epsilon) :
    |probeError - quietError| ≤ 2 * epsilon := by
  obtain ⟨loQuiet, hiQuiet⟩ := abs_le.mp hquiet
  obtain ⟨loProbe, hiProbe⟩ := abs_le.mp hprobe
  exact abs_le.mpr ⟨by linarith only [loProbe, hiQuiet], by linarith only [hiProbe, loQuiet]⟩

theorem pair_sound {base coupling quietError probeError low high epsilon : ℝ}
    {signal echo result : Bool}
    (hcoupling : coupling ∈ Set.Icc low high)
    (hquiet : |quietError| ≤ epsilon) (hprobe : |probeError| ≤ epsilon)
    (hresult : classifyPair (quiet base quietError)
      (probe base coupling probeError signal echo) low high epsilon echo = some result) :
    result = signal := by
  rw [classifyPair, contrast_eq] at hresult
  exact reading_sound hcoupling (contrast_error hquiet hprobe) hresult

theorem pair_complete {base coupling quietError probeError low high epsilon : ℝ}
    {signal echo : Bool}
    (hcoupling : coupling ∈ Set.Icc low high)
    (hquiet : |quietError| ≤ epsilon) (hprobe : |probeError| ≤ epsilon)
    (hwidth : high - low + 4 * epsilon < 1 / 2) :
    classifyPair (quiet base quietError)
      (probe base coupling probeError signal echo) low high epsilon echo = some signal := by
  rw [classifyPair, contrast_eq]
  exact reading_complete hcoupling (contrast_error hquiet hprobe) (by linarith only [hwidth])

/-- A unit drift of the base between the two measurements looks exactly
like a stimulus of size one at a shared base, even at the level of both
individual readings. The error and echo can be the same in both cases. -/
theorem shifted_base_alias (base coupling quietError probeError : ℝ) (echo : Bool) :
    (quiet base quietError, probe (base + 1) coupling probeError false echo) =
      (quiet base quietError, probe base coupling probeError true echo) := by
  refine Prod.ext ?_ ?_
  · rfl
  · simp only [probe, reading, indicator]
    ring

end Research.LocalDynamics.ProbeContrast
