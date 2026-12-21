import Token.Memory.Reverse

namespace NERVA.Token

/-!
# Chronological KV-window transpose

For one scalar coordinate, a window write is a linear map of the previous
rows and the newly appended row. The model describes logical positions,
independently of the physical ring-buffer layout.
-/

/-- Append while there is space in the window. -/
def windowAppend {n : ℕ} (previous : Fin n → ℝ) (new : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc previous new

/-- Drop the oldest row and append when the window is full. -/
def windowReplace {n : ℕ} (previous : Fin (n + 1) → ℝ) (new : ℝ) :
    Fin (n + 1) → ℝ :=
  windowAppend (fun i => previous i.succ) new

/-- A full write sends no cotangent to the evicted row. Other rows move
back one chronological slot in the reverse map. -/
def windowReplacePrevious {n : ℕ} (seed : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases 0 (fun i => seed i.castSucc)

/-- The transpose of a growing write splits the terminal cotangent at
the last row. -/
theorem windowAppend_pairing {n : ℕ} (previous : Fin n → ℝ) (new : ℝ)
    (seed : Fin (n + 1) → ℝ) :
    (∑ i, windowAppend previous new i * seed i) =
      (∑ i : Fin n, previous i * seed i.castSucc) + new * seed (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  simp [windowAppend]

/-- The transpose of a full write shifts the retained cotangents back,
prefixes a zero and sends the last cotangent to the new input. -/
theorem windowReplace_pairing {n : ℕ} (previous : Fin (n + 1) → ℝ) (new : ℝ)
    (seed : Fin (n + 1) → ℝ) :
    (∑ i, windowReplace previous new i * seed i) =
      (∑ i, previous i * windowReplacePrevious seed i) + new * seed (Fin.last n) := by
  rw [windowReplace, windowAppend_pairing, Fin.sum_univ_succ]
  simp [windowReplacePrevious]

@[simp]
theorem windowReplacePrevious_oldest {n : ℕ} (seed : Fin (n + 1) → ℝ) :
    windowReplacePrevious seed 0 = 0 := by
  simp [windowReplacePrevious]

/-- The cotangent from the readout and the cotangent from the next
state contribute additively to the predecessor. -/
theorem windowReplacePrevious_add {n : ℕ} (readout future : Fin (n + 1) → ℝ) :
    windowReplacePrevious (fun i => readout i + future i) =
      fun i => windowReplacePrevious readout i + windowReplacePrevious future i := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [windowReplacePrevious]

/-- Adding the two outgoing signals before the transpose is equivalent
to summing their two pairings with the full-write perturbation. -/
theorem windowReplace_two_seeds_pairing {n : ℕ} (previous : Fin (n + 1) → ℝ)
    (new : ℝ) (readout future : Fin (n + 1) → ℝ) :
    (∑ i, windowReplace previous new i * readout i) +
      (∑ i, windowReplace previous new i * future i) =
    (∑ i, previous i * windowReplacePrevious (fun j => readout j + future j) i) +
      new * (readout (Fin.last n) + future (Fin.last n)) := by
  rw [← Finset.sum_add_distrib]
  simpa only [mul_add] using
    windowReplace_pairing previous new (fun i => readout i + future i)

/-- Each full replacement removes one more oldest coordinate from the
support of a terminal cotangent propagated backward through the cache. -/
theorem windowReplacePrevious_iterate_zero {n : ℕ} (steps : ℕ)
    (seed : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (h : i.val < steps) :
    (windowReplacePrevious^[steps]) seed i = 0 := by
  induction steps generalizing i with
  | zero => omega
  | succ steps ih =>
    rw [Function.iterate_succ_apply']
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · intro hj
      simpa only [windowReplacePrevious, Fin.cases_succ] using
        ih j.castSucc (by simpa using Nat.lt_of_succ_lt_succ hj)

/-- After at least a window's worth of full replacements, a terminal
cache cotangent has no dependence on the original rows. Intermediate
readout seeds can still contribute before their rows are evicted. -/
theorem windowReplacePrevious_iterate_eq_zero {n : ℕ} (steps : ℕ)
    (seed : Fin (n + 1) → ℝ) (h : n + 1 ≤ steps) :
    (windowReplacePrevious^[steps]) seed = 0 := by
  funext i
  exact windowReplacePrevious_iterate_zero steps seed i (i.isLt.trans_le h)

end NERVA.Token
