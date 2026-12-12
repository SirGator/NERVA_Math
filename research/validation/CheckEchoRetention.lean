import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! E4. Retention of one old response after further experience.

Compare two frozen snapshots on the *same* active sensors and physical
ports. As in CheckEchoMargin, each active input contributes once at unit
gain with zero carry, no reset and no other drive. Extend both matrices
by zero on absent or disabled edges. This includes newly grown edges
in the comparison even when the old graph had no such connection.

Rational sums represent exact sums of the published finite binary weights.
Error bounds for sampled potentials must be checked separately. Neither
the comparison nor the intended port is available to the learner.
-/
namespace Research.EchoRetention

variable {Sensor Port : Type}
variable (active : Finset Sensor) (old fresh : Port → Sensor → ℚ)

def drive (p : Port) := ∑ i ∈ active, old p i

def decrease (p : Port) := ∑ i ∈ active, max (old p i - fresh p i) 0

/-- Count only loss on the incumbent and gain on this challenger. -/
def adverse (p q : Port) := decrease active old fresh p + decrease active fresh old q

def wins (value : Port → ℚ) (p : Port) :=
  0 < value p ∧ ∀ q, q ≠ p → value q < value p

def withinError (value : Port → ℚ) (ε : ℚ) :=
  ∀ p, drive active old p - ε ≤ value p ∧ value p ≤ drive active old p + ε

theorem drop_le (p : Port) :
    drive active old p - drive active fresh p ≤ decrease active old fresh p := by
  unfold drive decrease
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ _ => le_max_left _ _

/-- Lower bound on the remaining lead. Each endpoint contributes one
possible error on each of the two ports. -/
theorem lead {before after : Port → ℚ} {e₀ e₁ : ℚ}
    (initial : withinError active old before e₀)
    (final : withinError active fresh after e₁) (p q : Port) :
    before p - before q - (adverse active old fresh p q + 2 * (e₀ + e₁)) ≤
      after p - after q := by
  unfold adverse
  linarith only [drop_le active old fresh p, drop_le active fresh old q,
    (initial p).2, (initial q).1, (final p).1, (final q).2]

/-- A strict margin against every other port suffices. Nonnegative
sampled drives and at least two ports also exclude a silent maximum. -/
theorem retain [Nontrivial Port] {before after : Port → ℚ} {e₀ e₁ : ℚ}
    (initial : withinError active old before e₀)
    (final : withinError active fresh after e₁)
    (nonnegative : ∀ q, 0 ≤ after q) (p : Port)
    (gap : ∀ q, q ≠ p →
      adverse active old fresh p q + 2 * (e₀ + e₁) < before p - before q) :
    wins after p := by
  have strict (q : Port) (ne : q ≠ p) : after q < after p := by
    linarith only [gap q ne, lead active old fresh initial final p q]
  obtain ⟨q, ne⟩ := exists_ne p
  exact ⟨lt_of_le_of_lt (nonnegative q) (strict q ne), strict⟩

theorem retain_exact [Nontrivial Port] (nonnegative : ∀ q, ∀ i ∈ active, 0 ≤ fresh q i)
    (p : Port) (gap : ∀ q, q ≠ p →
      adverse active old fresh p q < drive active old p - drive active old q) :
    wins (drive active fresh) p := by
  apply retain active old fresh (before := drive active old) (e₀ := 0) (e₁ := 0)
  · simp [withinError]
  · simp [withinError]
  · exact fun q => Finset.sum_nonneg (nonnegative q)
  · simpa using gap

-- Synthetic examples, not fitted weights. The two patterns overlap
-- only at sensor 1. Initially the second port has no incoming edges.
def prior (p : Bool) (i : Fin 3) : ℚ :=
  if p then 0 else if i = 0 then 1/4 else if i = 1 then 3/4 else 0

def changed (gain : ℚ) (p : Bool) (i : Fin 3) : ℚ :=
  if p then (if i = 0 then 0 else if i = 1 then gain else 1/2)
  else if i = 2 then 0 else 1/4

def original : Finset (Fin 3) := {0, 1}
def novel : Finset (Fin 3) := {1, 2}

-- A loss of 1/2 plus a new input of 1/2 consumes the entire lead.
-- Equality gives a tie, hence no key.
theorem boundary :
    wins (drive original prior) false ∧
    adverse original prior (changed (1/2)) false true =
      drive original prior false - drive original prior true ∧
    drive original (changed (1/2)) false = drive original (changed (1/2)) true ∧
    ∀ p, ¬ wins (drive original (changed (1/2))) p := by
  unfold wins
  decide +kernel

-- Stronger growth on the shared sensor flips both responses. Correct
-- recognition of the novel pattern can coexist with forgetting the old one.
theorem interference :
    wins (drive original prior) false ∧ wins (drive novel prior) false ∧
    wins (drive novel (changed (3/4))) true ∧ wins (drive original (changed (3/4))) true := by
  unfold wins
  decide +kernel

-- A failed sufficient test is not a prediction of forgetting. Gain
-- on a different active input of the incumbent can offset the loss.
def compensated (p : Bool) (i : Fin 3) : ℚ :=
  if p = false ∧ i = 0 then 1 else changed (3/4) p i

theorem conservative :
    drive original prior false - drive original prior true <
      adverse original prior compensated false true ∧
    wins (drive original compensated) false ∧ wins (drive novel compensated) true := by
  unfold wins
  decide +kernel

end Research.EchoRetention
