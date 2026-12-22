module

public import Mathlib

@[expose] public section

/-! A fixed inclusive quorum window admits events by their delay from the
earliest quorum. The criterion applies to recorded delays with known labels. -/
namespace Research.ActionChoice.QuorumWindow

def Separates (desired forbidden : Set ℕ) (window : ℕ) : Prop :=
  (∀ delay ∈ desired, delay ≤ window) ∧ (∀ delay ∈ forbidden, window < delay)

/-- For nonempty samples with attained extrema, every separating window is
at least the latest desired delay and strictly below the earliest forbidden delay. -/
theorem separates_iff {desired forbidden : Set ℕ} {latest earliest window : ℕ}
    (latest_mem : latest ∈ desired) (latest_max : ∀ delay ∈ desired, delay ≤ latest)
    (earliest_mem : earliest ∈ forbidden)
    (earliest_min : ∀ delay ∈ forbidden, earliest ≤ delay) :
    Separates desired forbidden window ↔ latest ≤ window ∧ window < earliest := by
  constructor
  · intro h
    exact ⟨h.1 latest latest_mem, h.2 earliest earliest_mem⟩
  · rintro ⟨lower, upper⟩
    exact ⟨fun delay mem => (latest_max delay mem).trans lower,
      fun delay mem => upper.trans_le (earliest_min delay mem)⟩

/-- If the recorded classes overlap in delay, adjusting a single fixed
window cannot separate them. With a strict gap, the latest desired delay
is itself a valid window. -/
theorem exists_separating_iff {desired forbidden : Set ℕ} {latest earliest : ℕ}
    (latest_mem : latest ∈ desired) (latest_max : ∀ delay ∈ desired, delay ≤ latest)
    (earliest_mem : earliest ∈ forbidden)
    (earliest_min : ∀ delay ∈ forbidden, earliest ≤ delay) :
    (∃ window, Separates desired forbidden window) ↔ latest < earliest := by
  constructor
  · rintro ⟨window, h⟩
    obtain ⟨lower, upper⟩ :=
      (separates_iff latest_mem latest_max earliest_mem earliest_min).mp h
    exact lower.trans_lt upper
  · intro gap
    exact ⟨latest, (separates_iff latest_mem latest_max earliest_mem earliest_min).mpr
      ⟨le_rfl, gap⟩⟩

end Research.ActionChoice.QuorumWindow
