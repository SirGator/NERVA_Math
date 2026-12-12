import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! E5. Can isolated one-step responses compose under physical feedback?

A fixed reference vector for each previous port, including idle. The
first port is given (or separately measured). Only the actual preceding
choice is fed back. The planned sequence, training pairs, and margins
are external audit data. The proof makes no assumption about how the
one-step responses were acquired.

Rationals admit exact representations of finite binary measurements.
For a finite replay, check one vector per actual step and compare against
the row for the actual preceding output, never a teacher-forced prefix.
Unobserved steps and new contexts need their own error bounds.
-/
namespace Research.MotorChain

variable {Port : Type}

def winner (θ : ℚ) (v : Port → ℚ) (p : Port) :=
  θ < v p ∧ ∀ q, q ≠ p → v q < v p

/-- Only a unique maximum strictly above threshold sends a physical key. -/
noncomputable def choose (θ : ℚ) (v : Port → ℚ) : Option Port := by
  classical
  exact if h : ∃ p, winner θ v p then some h.choose else none

def near (ε : ℚ) (base actual : Port → ℚ) :=
  ∀ p, base p - ε ≤ actual p ∧ actual p ≤ base p + ε

/-- The selected port needs ε clearance over threshold and 2ε over
competitors. For idle, even the upper bounds may equal the threshold. -/
def margin (θ ε : ℚ) (base : Port → ℚ) : Option Port → Prop
  | some p => θ + ε < base p ∧ ∀ q, q ≠ p → base q + 2 * ε < base p
  | none => ∀ q, base q + ε ≤ θ

theorem step {θ ε : ℚ} {base actual : Port → ℚ} {next : Option Port}
    (valid : margin θ ε base next) (error : near ε base actual) :
    choose θ actual = next := by
  classical
  unfold choose
  cases next with
  | none =>
    have quiet : ¬∃ p, winner θ actual p := by
      rintro ⟨p, high, _⟩
      exact high.not_ge ((error p).2.trans (valid p))
    rw [dite_eq_right quiet]
  | some p =>
    have peak : winner θ actual p := by
      simp only [margin] at valid
      constructor
      · linarith [(error p).1, valid.1]
      · intro q ne
        linarith [(error p).1, (error q).2, valid.2 q ne]
    have existsPeak : ∃ p, winner θ actual p := ⟨p, peak⟩
    rw [dite_eq_left existsPeak]
    apply congrArg some
    by_contra ne
    exact (peak.2 _ ne).not_ge (existsPeak.choose_spec.2 p (Ne.symm ne)).le

def previous (start : Option Port) (output : Nat → Option Port) : Nat → Option Port
  | 0 => start
  | t + 1 => output t

/-- Pair checks include the transition from the last key to idle.
For an empty suffix the first response must already be idle. -/
def pairs (θ ε : ℚ) (reference : Option Port → Port → ℚ)
    (start : Option Port) (suffix : List Port) :=
  ∀ i ≤ suffix.length,
    margin θ ε (reference (previous start (fun t => suffix[t]?) i)) suffix[i]?

/-- A horizon can extend arbitrarily far beyond the last key. The result
is pointwise exact on every recorded window, with none for all indices
past the suffix. Errors may be adaptive and correlated in time. -/
theorem replay {θ ε : ℚ} (reference : Option Port → Port → ℚ)
    (start : Option Port) (suffix : List Port) (rows : Nat → Port → ℚ) (horizon : Nat)
    (trained : pairs θ ε reference start suffix)
    (rest : margin θ ε (reference none) none)
    (observed : ∀ i < horizon,
      near ε (reference (previous start (fun t => choose θ (rows t)) i)) (rows i)) :
    ∀ i < horizon, choose θ (rows i) = suffix[i]? := by
  intro i
  induction i with
  | zero => intro h; exact step (trained 0 (Nat.zero_le _)) (observed 0 h)
  | succ i ih =>
    intro h
    have error := observed (i + 1) h
    rw [previous, ih (by omega)] at error
    by_cases inside : i + 1 ≤ suffix.length
    · exact step (trained _ inside) error
    · rw [List.getElem?_eq_none (show suffix.length ≤ i by omega)] at error
      rw [List.getElem?_eq_none (by omega)]
      exact step rest error

/-- A previous port alone cannot guarantee two different continuations
(including a stop in one sequence and a key in the other). -/
theorem incompatible {θ ε : ℚ} {base : Port → ℚ} {a b : Option Port}
    (nonneg : 0 ≤ ε) (left : margin θ ε base a) (right : margin θ ε base b) : a = b := by
  have self : near ε base base := by intro p; constructor <;> linarith
  exact (step left self).symm.trans (step right self)

-- Isolate the excitatory self-connection in the absence of other drive.
-- 1/10 models the nominal value. The same threshold distinction holds
-- with the exact positive binary weight in place of that rational.
def selfDrive (gain : ℚ) (p : Bool) : ℚ := if p then gain else 0

theorem self_threshold (gain : ℚ) (positive : 0 < gain) :
    choose 0 (selfDrive gain) = some true ∧ choose gain (selfDrive gain) = none := by
  have error : near 0 (selfDrive gain) (selfDrive gain) := by simp [near]
  constructor
  · apply step _ error
    simp [margin, selfDrive, positive]
  · apply step _ error
    simp [margin, selfDrive, positive.le]

example : choose 0 (selfDrive (1/10)) = some true ∧
    choose (1/10) (selfDrive (1/10)) = none :=
  self_threshold _ (by decide +kernel)

-- The nearest binary32 value to 0.1 is slightly larger than 1/10.
-- A nominal decimal cutoff and conversion of both sides to f32 differ.
example : choose (1/10) (selfDrive (13421773/134217728)) = some true := by
  apply step (ε := 0) (base := selfDrive (13421773/134217728))
  · unfold margin
    decide +kernel
  · simp [near]

-- A lead of exactly 2ε permits a tie even above threshold.
theorem tie_boundary :
    near (1/4) (selfDrive (1/2)) (fun _ => 1/4) ∧
    winner 0 (selfDrive (1/2)) true ∧ choose 0 (fun _ : Bool => 1/4) = none := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · unfold near
    decide +kernel
  · unfold winner
    decide +kernel
  · have noPeak : ¬∃ p : Bool, winner 0 (fun _ => 1/4) p := by
      unfold winner
      decide +kernel
    unfold choose
    exact dite_eq_right noPeak

end Research.MotorChain
