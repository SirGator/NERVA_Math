import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! I02. Fixed-duration probe spike counts (or equally weighted paired
means), represented exactly as rationals. The first index is the repeatedly
presented stimulus, the second is the probe after g neutral windows.
All contrasts are external. Neither gain nor trace is fitted here. -/
namespace Research.HabituationContrast

inductive Stimulus where
  | X | Y
  deriving DecidableEq

open Stimulus
abbrev Table := Stimulus → Stimulus → ℚ
abbrev Series := ℕ → Table

def S (t : Table) := t X Y + t Y X - t X X - t Y Y
def recovery (t : Series) := S (t 1) - S (t 9)
def excess (on off : Series) (g : ℕ) := S (on g) - S (off g)

theorem directions (t : Table) : S t = (t Y X - t X X) + (t X Y - t Y Y) := by
  unfold S
  ring

/-- At each gap, all additive history, stimulus and common shifts cancel.
Conversely a zero contrast admits such a representation of the four cells.
This is a property of the table, not a causal identification result. -/
theorem zero_iff_additive (t : Table) :
    S t = 0 ↔ ∃ row col : Stimulus → ℚ, ∀ h p, t h p = row h + col p := by
  unfold S
  constructor
  · intro zero
    refine ⟨fun h => t h X, fun p => t X p - t X X, ?_⟩
    intro h p
    cases h <;> cases p <;> linarith only [zero]
  · rintro ⟨row, col, eq⟩
    simp only [eq]
    ring

theorem field_recovery (on off : Series) :
    recovery on - recovery off = excess on off 1 - excess on off 9 := by
  unfold recovery excess
  ring

/-! History-dependent global gain, with no match detector. -/
def scaled (gain strength : Stimulus → ℚ) : Table := fun h p => gain h * strength p

theorem scaling (gain strength : Stimulus → ℚ) :
    S (scaled gain strength) = (gain X - gain Y) * (strength Y - strength X) := by
  unfold S scaled
  ring

theorem scaling_excludes_both (gain strength : Stimulus → ℚ)
    (nonneg : ∀ p, 0 ≤ strength p) :
    ¬ (scaled gain strength X X < scaled gain strength Y X ∧
       scaled gain strength Y Y < scaled gain strength X Y) := by
  rintro ⟨dx, dy⟩
  rcases le_total (gain X) (gain Y) with le | le
  · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right le (nonneg Y))) dy
  · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right le (nonneg X))) dx

/-! Ideal differential model. The off series can already contain an
arbitrary interaction. The extra local depression is confined to the
repeated stimulus. q is the fraction retained per neutral window. -/
abbrev Shift := ℕ → Stimulus → ℚ

def adapted (off : Series) (row col : Shift) (amplitude : Stimulus → ℚ) (q : ℚ) :
    Series := fun g h p =>
  off g h p + row g h + col g p - if h = p then q ^ g * amplitude p else 0

section LocalTrace
variable (off : Series) (row col : Shift) (amplitude : Stimulus → ℚ) (q : ℚ)
local notation "active" => adapted off row col amplitude q

theorem excess_trace (g : ℕ) :
    excess active off g = q ^ g * (amplitude X + amplitude Y) := by
  simp [excess, S, adapted]
  ring

theorem gap_ratio : excess active off 9 = q ^ 8 * excess active off 1 := by
  rw [excess_trace, excess_trace]
  ring

/-- For a predeclared recovery fraction η, require a positive initial
excess, no sign reversal, and a drop of at least η times the initial
excess. The algebra is valid even beyond the intended η,q in [0,1]. -/
theorem strong_iff (η : ℚ) (positive : 0 < excess active off 1) :
    (0 ≤ excess active off 9 ∧
      η * excess active off 1 ≤ recovery active - recovery off) ↔ q ^ 8 ≤ 1 - η := by
  rw [field_recovery, gap_ratio]
  have nonneg : 0 ≤ q ^ 8 * excess active off 1 :=
    mul_nonneg (Even.pow_nonneg (by decide : Even 8) q) positive.le
  rw [and_iff_right nonneg]
  calc
    _ ↔ q ^ 8 * excess active off 1 ≤ (1 - η) * excess active off 1 := by
      constructor <;> intro eq <;> linarith only [eq]
    _ ↔ _ := mul_le_mul_iff_left₀ positive

end LocalTrace

namespace Counterexample
-- Two different probe strengths. Only history X at short delay
-- triggers a nonspecific gain change and optionally a baseline shift.
def strength : Stimulus → ℚ | X => 20 | Y => 6
def off : Series := fun _ _ p => strength p
def gain (g : ℕ) (h : Stimulus) : ℚ := if g = 1 ∧ h = X then 1/2 else 1
def on (shift : ℚ) : Series := fun g h p =>
  scaled (gain g) strength h p + if g = 1 ∧ h = X then shift else 0

-- Pure scaling mimics positive contrast and full recovery.
example : excess (on 0) off 1 = 7 ∧ excess (on 0) off 9 = 0 ∧
    recovery (on 0) - recovery off = 7 := by decide +kernel

-- Adding a history-only shift also mimics both directional effects.
example : on 5 1 X X < on 5 1 Y X ∧ on 5 1 Y Y < on 5 1 X Y ∧
    excess (on 5) off 1 = 7 ∧ excess (on 5) off 9 = 0 := by decide +kernel
end Counterexample

/-! Worst-case propagation, assuming an externally justified bound per
cell. This says nothing about statistical precision from a given sample. -/
private theorem difference_error {a b c d e : ℚ}
    (ha : |a - c| ≤ e) (hb : |b - d| ≤ e) :
    |(a - b) - (c - d)| ≤ 2 * e := by
  obtain ⟨alo, ahi⟩ := abs_le.mp ha
  obtain ⟨blo, bhi⟩ := abs_le.mp hb
  apply abs_le.mpr
  constructor <;> linarith

theorem contrast_error {t u : Table} {e : ℚ} (bound : ∀ h p, |t h p - u h p| ≤ e) :
    |S t - S u| ≤ 4 * e := by
  have regroup (v : Table) : S v = (v Y X - v X X) - (v Y Y - v X Y) := by
    unfold S
    ring
  rw [regroup, regroup, show 4 * e = 2 * (2 * e) by ring]
  exact difference_error (difference_error (bound Y X) (bound X X))
    (difference_error (bound Y Y) (bound X Y))

def within (t u : Series) (e : ℚ) :=
  ∀ g, g = 1 ∨ g = 9 → ∀ h p, |t g h p - u g h p| ≤ e

theorem recovery_error {t u : Series} {e : ℚ} (bound : within t u e) :
    |recovery t - recovery u| ≤ 8 * e := by
  rw [show 8 * e = 2 * (4 * e) by ring]
  exact difference_error (contrast_error (bound 1 (.inl rfl)))
    (contrast_error (bound 9 (.inr rfl)))

theorem field_error {on off on' off' : Series} {e : ℚ}
    (ha : within on on' e) (hb : within off off' e) :
    |(recovery on - recovery off) - (recovery on' - recovery off')| ≤ 16 * e := by
  rw [show 16 * e = 2 * (8 * e) by ring]
  exact difference_error (recovery_error ha) (recovery_error hb)

end Research.HabituationContrast
