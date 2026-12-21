import Mathlib

namespace NERVA.Token

/-- Number of transitions of one continuation through a given number of waves.
A finished continuation leaves the batch and contributes zero thereafter. -/
def laneTransitions : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | waves + 1, length + 1 => 1 + laneTransitions waves length

theorem laneTransitions_eq_min (waves length : ℕ) :
    laneTransitions waves length = min waves length := by
  induction waves generalizing length with
  | zero => simp [laneTransitions]
  | succ waves ih =>
    cases length with
    | zero => simp [laneTransitions]
    | succ length =>
      rw [laneTransitions, ih]
      omega

/-- Structural work summed over the lanes, excluding operations internal
to a token transition. -/
def packedTransitions (waves : ℕ) (lengths : List ℕ) : ℕ :=
  (lengths.map (laneTransitions waves)).sum

/-- The runtime width schedule drops completed lanes and advances the rest. -/
def waveWidths : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | waves + 1, lengths =>
    (lengths.map (fun length => if length = 0 then 0 else 1)).sum ::
      waveWidths waves (lengths.map Nat.pred)

private theorem packedTransitions_succ (waves : ℕ) (lengths : List ℕ) :
    packedTransitions (waves + 1) lengths =
      (lengths.map (fun length => if length = 0 then 0 else 1)).sum +
        packedTransitions waves (lengths.map Nat.pred) := by
  induction lengths with
  | nil => simp [packedTransitions]
  | cons length rest ih =>
    have zero : laneTransitions waves 0 = 0 := by simp [laneTransitions_eq_min]
    cases length <;> simp only [packedTransitions, List.map_cons, List.sum_cons,
      laneTransitions, zero, Nat.pred_zero, Nat.pred_succ, Nat.succ_ne_zero, if_false, if_true,
      Nat.zero_add] at ih ⊢ <;> omega

/-- Summing the wave widths recovers precisely the independent lane work. -/
theorem waveWidths_sum (waves : ℕ) (lengths : List ℕ) :
    (waveWidths waves lengths).sum = packedTransitions waves lengths := by
  induction waves generalizing lengths with
  | zero =>
    simp [waveWidths, packedTransitions, laneTransitions]
  | succ waves ih =>
    rw [waveWidths, List.sum_cons, ih, packedTransitions_succ]

/-- A horizon covering the longest continuation executes exactly the useful
transitions, regardless of the spread of continuation lengths. -/
theorem packedTransitions_eq_sum (waves : ℕ) (lengths : List ℕ)
    (covers : ∀ length ∈ lengths, length ≤ waves) :
    packedTransitions waves lengths = lengths.sum := by
  unfold packedTransitions
  induction lengths with
  | nil => rfl
  | cons length rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [laneTransitions_eq_min, min_eq_right (covers length (by simp))]
    rw [ih (fun l hl => covers l (by simp [hl]))]

/-- Keeping every lane active for the whole horizon may add work, and the
structural saving is exactly the sum of the unused slots in each lane. -/
theorem packedTransitions_padding_gap (waves : ℕ) (lengths : List ℕ)
    (covers : ∀ length ∈ lengths, length ≤ waves) :
    packedTransitions waves lengths + (lengths.map (waves - ·)).sum =
      lengths.length * waves := by
  rw [packedTransitions_eq_sum waves lengths covers]
  induction lengths with
  | nil => simp
  | cons length rest ih =>
    have bound := covers length (by simp)
    have tail := ih (fun l hl => covers l (by simp [hl]))
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Replaying the prefix in every continuation adds one prefix per extra
continuation. With at least one branch there is no subtraction ambiguity. -/
theorem sharedPrefix_transition_savings (prefixLength waves : ℕ) (first : ℕ) (rest : List ℕ)
    (covers : ∀ length ∈ first :: rest, length ≤ waves) :
    prefixLength + packedTransitions waves (first :: rest) + rest.length * prefixLength =
      (first :: rest).length * prefixLength + (first :: rest).sum := by
  rw [packedTransitions_eq_sum waves (first :: rest) covers]
  simp only [List.length_cons, Nat.succ_mul]
  omega

end NERVA.Token
