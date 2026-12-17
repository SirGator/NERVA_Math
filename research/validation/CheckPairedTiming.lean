import Research.ActionChoice.PairedTiming

open Research.ActionChoice.PairedTiming
open Research.Scaling.CapacityAudit (decodes)
open Research.Temporal.Integration (potential)

-- First addressed arrivals at 342 and 344, in µs. Omit B's later third pulse.
private def a : ℤ × ℤ := (1175, 1248)
private def b : ℤ × ℤ := (1129, 1217)

private def pairedGaps (radius : ℤ) (label : Bool) : Set ℤ :=
  gaps (if label then b.2 - b.1 else a.2 - a.1) radius radius

example : ∃ read, decodes (pairedGaps 3) id read := by
  exact (ordered_gap_decoder_iff (by decide) (by decide) (by decide)).mpr (by decide)

example : ¬ ∃ read, decodes (pairedGaps 8) id read := by
  exact (ordered_gap_decoder_iff (by decide) (by decide) (by decide)).not.mpr (by decide)

example : ¬ ∃ read, decodes (pairedGaps 40) id read := by
  exact (ordered_gap_decoder_iff (by decide) (by decide) (by decide)).not.mpr (by decide)

-- The same nominal path delay translates the pair but preserves the gap.
example (shift : ℤ) :
    (a.2 + shift + 1970) - (a.1 + shift + 1970) = 73 ∧
    (b.2 + shift + 1970) - (b.1 + shift + 1970) = 88 := by
  rw [relative_delay, relative_delay]
  decide

-- A common shift of just 40 µs in either direction can trade the absolute
-- nearest fixed template, even though no relative timing changed.
example : pairDistance (a.1 - 40, a.2 - 40) b = 15 ∧
    pairDistance (a.1 - 40, a.2 - 40) a = 80 ∧
    pairDistance (b.1 + 40, b.2 + 40) a = 15 ∧
    pairDistance (b.1 + 40, b.2 + 40) b = 80 := by decide

example {near far : ℤ} (ha : near ∈ pairedGaps 3 false)
    (hb : far ∈ pairedGaps 3 true) : |near - 73| ≤ 6 ∧ 9 ≤ |far - 73| := by
  have hs := centered_separation (by decide : (0 : ℤ) ≤ 3) (by decide : (0 : ℤ) ≤ 3)
    (by decide : (73 : ℤ) + (3+3) < 88-(3+3)) ha hb
  obtain ⟨farLow, _⟩ := (gap_mem_iff (by decide : (0 : ℤ) ≤ 3) (by decide : (0 : ℤ) ≤ 3)).mp hb
  change 88-(3+3) ≤ far at farLow
  exact ⟨hs.1, by rw [abs_of_nonneg (by omega)]; omega⟩

example {τ : ℝ} (decay : 0 < τ) :
    ∃ threshold : ℝ, 1.125 < threshold ∧
      (∀ gap ≤ 6, threshold < potential 1.125 1.125 gap τ) ∧
      (∀ gap, 9 ≤ gap → potential 1.125 1.125 gap τ < threshold) :=
  passive_coincidence_separator (by norm_num) decay (by norm_num)
