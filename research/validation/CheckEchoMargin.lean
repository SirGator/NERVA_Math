import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! E2, a conditional readout test for research/examples/echo.rs.

At start + 10 µs, one excitatory arrival per active, connected sensor,
unit gain, zero carry, no reset, no competing inputs. A support is the
set of sources of the actual frozen edges to a port. A missing edge is
not an edge with a positive lower bound. Stable calibration supports
may be used in their place only after checking equality. No claim about
formation, depression, or glyph identity is made here.

Exact rational sums can represent the recorded finite binary weights.
The error bound for the sampled drives must be justified separately.
Trial labels and the following checks are exclusively for evaluation.
-/
namespace Research.EchoMargin

variable {Sensor Port Trial : Type} [DecidableEq Sensor]
variable (support : Port → Finset Sensor) (active : Finset Sensor)

def drive (w : Port → Sensor → ℚ) (p : Port) : ℚ :=
  ∑ i ∈ active ∩ support p, w p i

def overlap (p : Port) : ℚ := (active ∩ support p).card

def bounded (lo hi : ℚ) (w : Port → Sensor → ℚ) :=
  ∀ p, ∀ i ∈ support p, lo ≤ w p i ∧ w p i ≤ hi

-- The Rust actuator abstains both at zero and at a tie.
def wins (value : Port → ℚ) (p : Port) :=
  0 < value p ∧ ∀ q, q ≠ p → value q < value p

variable {lo hi : ℚ} {w : Port → Sensor → ℚ}

theorem envelope (weights : bounded support lo hi w) (p : Port) :
    overlap support active p * lo ≤ drive support active w p ∧
    drive support active w p ≤ overlap support active p * hi := by
  have lower := Finset.sum_le_sum (s := active ∩ support p)
    (fun i h => (weights p i (Finset.mem_inter.mp h).2).1)
  have upper := Finset.sum_le_sum (s := active ∩ support p)
    (fun i h => (weights p i (Finset.mem_inter.mp h).2).2)
  simpa only [Finset.sum_const, nsmul_eq_mul, overlap, drive] using And.intro lower upper

-- A common upper bound below threshold justifies the no-reset premise
-- in the idealized single synchronous volley.
theorem subthreshold (weights : bounded support lo hi w)
    (capacity : active.card ≤ 80) (unit : hi ≤ 1) (p : Port) :
    drive support active w p < 2048 := by
  have count : overlap support active p ≤ 80 := by
    unfold overlap
    exact_mod_cast (show (active ∩ support p).card ≤ 80 from
      (Finset.card_le_card Finset.inter_subset_left).trans capacity)
  have lim := mul_le_mul_of_nonneg_left unit
    (show 0 ≤ overlap support active p from Nat.cast_nonneg _)
  linarith [(envelope support active weights p).2]

theorem robust (weights : bounded support lo hi w) (nonneg : 0 ≤ hi)
    (p : Port) (other : ∃ q, q ≠ p) (measured : Port → ℚ) (ε : ℚ)
    (error : ∀ q, drive support active w q - ε ≤ measured q ∧
      measured q ≤ drive support active w q + ε)
    (gap : ∀ q, q ≠ p →
      overlap support active q * hi + 2 * ε < overlap support active p * lo) :
    wins measured p := by
  have lower := (envelope support active weights p).1
  obtain ⟨q, ne⟩ := other
  constructor
  · have rival := mul_nonneg (show 0 ≤ overlap support active q from Nat.cast_nonneg _) nonneg
    linarith [(error p).1, (error p).2, gap q ne]
  · intro j hj
    linarith [(error p).1, (error j).2, (envelope support active weights j).2, gap j hj]

/-- Sharp for independent interval uncertainty on each existing edge.
One frozen set of weights is used across the whole test suite. Necessity
is for the guarantee over *all* allowed weights, not a particular learned
matrix. If a margin fails, assign the intended port the lower endpoint
and all others the upper endpoint. -/
theorem suite_iff [DecidableEq Port] [Nontrivial Port] (inputs : Trial → Finset Sensor)
    (target : Trial → Port) (nonneg : 0 ≤ lo) (ordered : lo ≤ hi) :
    (∀ w, bounded support lo hi w →
      ∀ t, wins (drive support (inputs t) w) (target t)) ↔
    ∀ t q, q ≠ target t →
      overlap support (inputs t) q * hi < overlap support (inputs t) (target t) * lo := by
  constructor
  · intro always t q ne
    let extreme := fun (p : Port) (_ : Sensor) => if p = target t then lo else hi
    have allowed : bounded support lo hi extreme := by
      intro p _ _
      unfold extreme
      split <;> simp [ordered]
    have strict := (always extreme allowed t).2 q ne
    simpa [drive, overlap, extreme, ne, nsmul_eq_mul] using strict
  · intro gap w bounds t
    apply robust support (inputs t) bounds (nonneg.trans ordered) (target t)
      (exists_ne _) _ 0
    · simp
    · simpa using gap t

-- Synthetic controls. Three ports, each supported by the other two
-- indices. Every sensor participates twice. No exclusive detector exists.
def shared (p : Fin 3) : Finset (Fin 3) := Finset.univ.erase p

example : ∀ p, ∀ i ∈ shared p, ∃ q, q ≠ p ∧ i ∈ shared q := by decide

example : ∀ w, bounded shared (3/4) 1 w → ∀ p, wins (drive shared (shared p) w) p := by
  rw [suite_iff (lo := 3/4) (hi := 1) shared shared (fun p => p)
    (by decide +kernel) (by decide +kernel)]
  decide +kernel

-- Two weak intended inputs versus one strong input at each rival.
-- At equality there is no unique maximum. With smaller weights the
-- intended motor loses despite having strictly more matching sensors.
def weakened (v : ℚ) (p _ : Fin 3) : ℚ := if p = 0 then v else 1

example : bounded shared (1/2) 1 (weakened (1/2)) ∧
    drive shared (shared 0) (weakened (1/2)) 0 = drive shared (shared 0) (weakened (1/2)) 1 ∧
    ¬wins (drive shared (shared 0) (weakened (1/2))) 0 := by
  unfold bounded wins
  decide +kernel

example : bounded shared (1/4) 1 (weakened (1/4)) ∧
    overlap shared (shared 0) 1 < overlap shared (shared 0) 0 ∧
    drive shared (shared 0) (weakened (1/4)) 0 < drive shared (shared 0) (weakened (1/4)) 1 := by
  unfold bounded
  decide +kernel

end Research.EchoMargin
