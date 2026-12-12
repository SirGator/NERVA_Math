import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-! H120. One emitted copy spike, 8 regions, distinct recipients per key.
All sums here are exact mathematical sums of contact strengths before
background, inhibition and thresholding. No claim about floating-point
accumulation order, actual spike counts, or convergence of training. -/
namespace Research.TerminalCopyBudget

theorem nominal :
    (16 : ℚ)*(9/10) = 32*(45/100) ∧ (16 : ℚ)*(9/10) = 144/10 ∧
    (8*16 : ℚ)*(9/10) = (8*32)*(45/100) ∧ (128 : ℚ)*(9/10) = 1152/10 ∧
    (256 : ℚ)*(9/10) = 2304/10 := by norm_num

/-- Only the two positive, normal binary32 exponent bins 125 and 126.
The exponent bias is 127 and the fraction has 23 bits. -/
def strength (word : ℕ) : ℚ :=
  ((2^23 + word % 2^23 : ℕ) : ℚ) * 2^(word / 2^23 - 125) / 2^25

def high := strength 0x3f666666
def low := strength 0x3ee66666

theorem words :
    (0x3f666666 : ℕ) / 2^23 = 126 ∧ (0x3ee66666 : ℕ) / 2^23 = 125 ∧
    (2^23 + 0x3f666666 % 2^23 : ℕ) = 15099494 ∧
    (2^23 + 0x3ee66666 % 2^23 : ℕ) = 15099494 ∧
    high = 7549747/2^23 ∧ low = 7549747/2^24 := by
  norm_num [high, low, strength]

/-- At the respective spacings 2⁻²⁴ and 2⁻²⁵, both decimal targets have
the same unique nearest integer significand. Compare scaled distances. -/
theorem nearest (m : ℕ) (h : m ≠ 15099494) :
    (9*2^24 - 10*15099494 : ℤ).natAbs < (9*2^24 - 10*m : ℤ).natAbs ∧
    (45*2^25 - 100*15099494 : ℤ).natAbs < (45*2^25 - 100*m : ℤ).natAbs := by
  omega

theorem dyadic :
    16*high = 32*low ∧ 16*high = 7549747/524288 ∧
    128*high = 256*low ∧ 128*high = 7549747/65536 ∧
    256*high = 2*(256*low) := by
  norm_num [high, low, strength]

/-- Toy recipients at rest with no other input. The relative number
crossing threshold can reverse at equal total strength. -/
def active (n : ℕ) (weight threshold : ℚ) := if threshold ≤ weight then n else 0

theorem reversal :
    active 128 high (3/5) = 128 ∧ active 256 low (3/5) = 0 ∧
    active 128 high (2/5) = 128 ∧ active 256 low (2/5) = 256 := by
  norm_num [active, high, low, strength]

/-- S contains the whole common dynamical state, including the decoder,
own-action queue, timers and random state. X supplies the matched external
inputs. An event is the copy neuron's actual spike for one key. D is the
full vector of drives to recipients, with silent drive shared by both arms.
The differing wiring can affect the transition only through this vector. -/
structure Model (S X Key D : Type) where
  event : S → X → Option Key
  silent : D
  step : S → X → D → S

variable {S X Key D : Type} (m : Model S X Key D) (start : S)
variable (a b : Key → D) (u v : ℕ → X)

def drive (wire : Key → D) : Option Key → D
  | none => m.silent
  | some k => wire k

/-- State at i precedes the delivery in tick i. -/
def state (wire : Key → D) (input : ℕ → X) : ℕ → S
  | 0 => start
  | i+1 =>
    let s := state wire input i
    m.step s (input i) (drive m wire (m.event s (input i)))

/-- It suffices to check effective drive agreement on the first run.
No assumption about copies in the second trajectory is needed. -/
theorem prefix_eq {n : ℕ} (same : ∀ i < n, u i = v i)
    (matchDrive : ∀ i < n, ∀ k, m.event (state m start a u i) (u i) = some k → a k = b k) :
    ∀ j ≤ n, state m start a u j = state m start b v j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [state, state, ← ih (Nat.le_of_succ_le hj), ← same i hj]
    cases ev : m.event (state m start a u i) (u i) with
    | none => rfl
    | some k => simp only [drive, matchDrive i hj k ev]

theorem silent_prefix {n : ℕ} (same : ∀ i < n, u i = v i)
    (absent : ∀ i < n, m.event (state m start a u i) (u i) = none) :
    ∀ j ≤ n, state m start a u j = state m start b v j := by
  apply prefix_eq m start a b u v same
  intro i hi k ev
  rw [absent i hi] at ev
  contradiction

/-- Different states demand an earlier matched-state tick where an actual
own copy was routed differently and the very next states diverged.
Equal scalar sums do not imply equal drive vectors. -/
theorem divergence {n : ℕ} (same : ∀ i < n, u i = v i)
    (changed : state m start a u n ≠ state m start b v n) :
    ∃ i < n, ∃ k, state m start a u i = state m start b v i ∧
      m.event (state m start a u i) (u i) = some k ∧ a k ≠ b k ∧
      state m start a u (i+1) ≠ state m start b v (i+1) := by
  induction n with
  | zero => exact False.elim (changed rfl)
  | succ i ih =>
    by_cases prior : state m start a u i = state m start b v i
    · have input := same i (Nat.lt_succ_self _)
      have next := changed
      rw [state, state, ← prior, ← input] at next
      cases ev : m.event (state m start a u i) (u i) with
      | none => exact False.elim (next (by rw [ev]; rfl))
      | some k =>
        refine ⟨i,Nat.lt_succ_self _,k,prior,ev,?_,changed⟩
        intro equal
        exact next (by simp only [ev, drive, equal])
    · obtain ⟨j,hj,h⟩ := ih (fun j hj => same j (Nat.lt_succ_of_lt hj)) prior
      exact ⟨j,Nat.lt_succ_of_lt hj,h⟩

end Research.TerminalCopyBudget
