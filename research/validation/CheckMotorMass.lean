import NERVA.Learning.Competition
import NERVA.Dynamics.Membrane

/-!
Post hoc interventions on **frozen** excitatory afferents to one motor cell.
The full row is the current positive contact set, indexed by contact ID.
Count parallel contacts separately. The observation x assigns each contact
its nonnegative contribution per unit weight in a fixed sample. A fixed
arrival trace is an assumption, not a consequence of changing the weights.
Delays, inhibition, carry, adaptation, rounding and recurrence may alter a
live sample. These calculations are not a learning rule or a spike decoder.
-/
namespace Research.MotorMass
noncomputable section

open NERVA

def drive (s : Finset ℕ) (w x : ℕ → ℝ) := ∑ i ∈ s, w i * x i

def restoreFraction {ι : Type*} (current initial : ι → ℝ) (amount : ℝ) (i : ι) :=
  current i + amount * (initial i - current i)

/-- Interpolation between two admissible weights stays in the allowed interval. -/
theorem restoreFraction_bounds {ι : Type*} (current initial : ι → ℝ) (i : ι)
    (amount lo hi : ℝ) (fraction : 0 ≤ amount ∧ amount ≤ 1)
    (hc : lo ≤ current i ∧ current i ≤ hi) (hi₀ : lo ≤ initial i ∧ initial i ≤ hi) :
    lo ≤ restoreFraction current initial amount i ∧
      restoreFraction current initial amount i ≤ hi := by
  have rest : 0 ≤ 1 - amount := sub_nonneg.mpr fraction.2
  have lower := add_le_add (mul_le_mul_of_nonneg_left hc.1 rest)
    (mul_le_mul_of_nonneg_left hi₀.1 fraction.1)
  have upper := add_le_add (mul_le_mul_of_nonneg_left hc.2 rest)
    (mul_le_mul_of_nonneg_left hi₀.2 fraction.1)
  unfold restoreFraction
  exact ⟨by linarith only [lower], by linarith only [upper]⟩

/-- On a held arrival sample, the excitatory drive also interpolates linearly. -/
theorem restoreFraction_drive (s : Finset ℕ) (current initial x : ℕ → ℝ) (amount : ℝ) :
    drive s (restoreFraction current initial amount) x =
      (1 - amount) * drive s current x + amount * drive s initial x := by
  unfold drive
  calc
    _ = ∑ i ∈ s, ((1 - amount) * (current i * x i) + amount * (initial i * x i)) :=
      Finset.sum_congr rfl fun i _ => by unfold restoreFraction; ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

section Row
variable (s : Finset ℕ) (w : ℕ → ℝ) (M : ℝ)

/-- The only possible common multiplier that recovers a reference mass M. -/
theorem only_scale (positive : 0 < ∑ i ∈ s, w i) (gain : ℝ) :
    (∑ i ∈ s, w i * gain) = M ↔ gain = M / ∑ i ∈ s, w i := by
  rw [← Finset.sum_mul, eq_div_iff positive.ne', mul_comm gain]

theorem empty_row (zero : (∑ i ∈ s, w i) = 0) (request : 0 < M) (gain : ℝ) :
    (∑ i ∈ s, w i * gain) ≠ M := by
  rw [← Finset.sum_mul, zero, zero_mul]
  exact request.ne

/-- Check the actual per-contact cap before claiming exact linear rescaling.
The inherited projectLinear_sum and projectLinear_no_revival handle mass
and support. Clipping is a separate intervention. -/
theorem cap_criterion (positive : 0 < ∑ i ∈ s, w i) (cap : ℝ) :
    (∀ i ∈ s, projectLinear w s M i ≤ cap) ↔
      ∀ i ∈ s, w i * M ≤ cap * ∑ j ∈ s, w j := by
  simp only [projectLinear, ← mul_div_assoc, div_le_iff₀ positive]

theorem scaled_drive (x : ℕ → ℝ) :
    drive s (projectLinear w s M) x = (M / ∑ i ∈ s, w i) * drive s w x := by
  unfold drive projectLinear
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Relative preference within one cell survives a positive scalar on a
fixed trace. An ordering across cells need not survive different gains. -/
theorem selectivity (positive : 0 < ∑ i ∈ s, w i) (request : 0 < M) (x y : ℕ → ℝ) :
    drive s (projectLinear w s M) x < drive s (projectLinear w s M) y ↔
      drive s w x < drive s w y := by
  rw [scaled_drive, scaled_drive, mul_lt_mul_iff_right₀ (div_pos request positive)]

/-- For two different cells, correct for the current masses before comparing
the reference-scaled drives. This check also allows unequal reference masses. -/
theorem between_cells (t : Finset ℕ) (z x y : ℕ → ℝ) (N : ℝ)
    (left : 0 < ∑ i ∈ s, w i) (right : 0 < ∑ i ∈ t, z i) :
    drive s (projectLinear w s M) x < drive t (projectLinear z t N) y ↔
      M * drive s w x * (∑ i ∈ t, z i) < N * drive t z y * (∑ i ∈ s, w i) := by
  rw [scaled_drive, scaled_drive, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ left right]

/-- Identical total weight only locates a response in an interval. -/
theorem envelope (x : ℕ → ℝ) (lo hi : ℝ) (mass : (∑ i ∈ s, w i) = M)
    (exc : ∀ i ∈ s, 0 ≤ w i) (bounds : ∀ i ∈ s, lo ≤ x i ∧ x i ≤ hi) :
    M * lo ≤ drive s w x ∧ drive s w x ≤ M * hi := by
  rw [← mass, Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_left (bounds i h).1 (exc i h),
    Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_left (bounds i h).2 (exc i h)⟩

/-- Even after ideal restoration, the threshold cannot be reached by
these contacts alone if the product of reference mass and the greatest
observed input per unit weight is too small. -/
theorem below_threshold (x : ℕ → ℝ) (hi θ : ℝ)
    (positive : 0 < ∑ i ∈ s, w i) (request : 0 ≤ M) (exc : ∀ i ∈ s, 0 ≤ w i)
    (bounds : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ hi) (weak : M * hi < θ) :
    drive s (projectLinear w s M) x < θ := by
  have nonneg (i) (hi : i ∈ s) : 0 ≤ projectLinear w s M i :=
    mul_nonneg (exc i hi) (div_nonneg request positive.le)
  exact lt_of_le_of_lt (envelope s _ M x 0 hi
    (projectLinear_sum w s M positive.ne') nonneg bounds).2 weak

/-- A common-mode volley drives two equal-mass cells equally even when
their relative weights differ. A silent row of inputs is the case c=0. -/
theorem common_drive (x : ℕ → ℝ) (c : ℝ) (mass : (∑ i ∈ s, w i) = M)
    (same : ∀ i ∈ s, x i = c) : drive s w x = M * c := by
  rw [← mass, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i h => by rw [same i h]

/-- Matched flat-weight control. Only use it on the positive contact set,
to avoid inventing afferents or reviving zero weights. -/
def flat (s : Finset ℕ) (M : ℝ) (_ : ℕ) := M / s.card

theorem flat_mass (nonempty : s.Nonempty) : (∑ i ∈ s, flat s M i) = M := by
  have pos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  simp only [flat, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem flat_drive (x : ℕ → ℝ) :
    drive s (flat s M) x = M * ((∑ i ∈ s, x i) / s.card) := by
  unfold drive flat
  rw [← Finset.mul_sum]
  ring

/-- The uniform control retains only the mean afferent input. Distinct
wiring can still carry selectivity if the two observed means differ. -/
theorem flat_collision (t : Finset ℕ) (x y : ℕ → ℝ)
    (same : (∑ i ∈ s, x i) / s.card = (∑ i ∈ t, y i) / t.card) :
    drive s (flat s M) x = drive t (flat t M) y := by
  rw [flat_drive, flat_drive, same]

end Row

/-- One isolated sample, two cells, only one crossing the common residual
threshold. This criterion does not model a population vote across time. -/
def uniqueCrossing (d : Bool → ℝ) (θ : ℝ) (p : Bool) :=
  θ ≤ d p ∧ d (!p) < θ

/-- If both drives increase under restoration, a unique crossing exists
at this sample precisely between the two cells' crossing fractions.
The lower endpoint includes the target's threshold equality. The upper
endpoint excludes the competitor's threshold equality. -/
theorem restoration_crossing (current initial : Bool → ℝ) (θ amount : ℝ) (p : Bool)
    (rises : ∀ q, current q < initial q) :
    uniqueCrossing (restoreFraction current initial amount) θ p ↔
      (θ - current p) / (initial p - current p) ≤ amount ∧
        amount < (θ - current (!p)) / (initial (!p) - current (!p)) := by
  unfold uniqueCrossing restoreFraction
  rw [div_le_iff₀ (sub_pos.mpr (rises p)), lt_div_iff₀ (sub_pos.mpr (rises (!p)))]
  constructor
  · intro h
    constructor <;> linarith only [h.1, h.2]
  · intro h
    constructor <;> linarith only [h.1, h.2]

theorem tie (d : Bool → ℝ) (θ : ℝ) (p : Bool) (equal : d p = d (!p)) :
    ¬ uniqueCrossing d θ p := by
  rintro ⟨hit, miss⟩
  exact miss.not_ge (equal ▸ hit)

section Contrast
-- Two afferents seen by both motors. The two rows and the two inputs are
-- mirror images. This is a sufficient condition, not a fitted solution.
def pair : Finset ℕ := {0, 1}
def mirror (hi lo : ℝ) (p : Bool) (i : ℕ) := if i = p.toNat then hi else lo

variable (M a b u v : ℝ)

def response (target motor : Bool) :=
  drive pair (projectLinear (mirror a b motor) pair M) (mirror u v target)

theorem symmetric (p : Bool) :
    response M a b u v p p = M / (a + b) * (a * u + b * v) ∧
    response M a b u v p (!p) = M / (a + b) * (a * v + b * u) := by
  unfold response
  rw [scaled_drive, scaled_drive]
  cases p <;> simp [drive, mirror, pair, add_comm]

/-- If the weight contrast and observed stimulus contrast have the same
positive sign, both mirrored targets have a strictly positive lead. -/
theorem separation (mass : 0 < M) (weights : 0 ≤ b ∧ b < a)
    (features : 0 ≤ v ∧ v < u) (p : Bool) :
    response M a b u v p (!p) < response M a b u v p p := by
  rw [(symmetric M a b u v p).1, (symmetric M a b u v p).2]
  apply mul_lt_mul_of_pos_left _ (div_pos mass (by linarith))
  nlinarith [mul_pos (sub_pos.mpr weights.2) (sub_pos.mpr features.2)]

/-- For an already specified residual threshold θ, the half-gap must cover
its distance from the midpoint and any verified absolute drive error.
Each target is checked with the same mass M, weights, threshold and error. -/
theorem symmetric_crossing (mass : 0 < M) (weights : 0 ≤ b ∧ b < a)
    (features : 0 ≤ v ∧ v < u) (θ ε : ℝ) (actual : Bool → Bool → ℝ)
    (measured : ∀ p q, |actual p q - response M a b u v p q| ≤ ε)
    (margin : 2 * (|θ - M * (u + v) / 2| + ε) <
      M / (a + b) * (a - b) * (u - v)) :
    0 < θ ∧ ∀ p, uniqueCrossing (actual p) θ p := by
  have pos : 0 < a + b := by linarith
  have centered : M / (a + b) * (a * u + b * v) +
      M / (a + b) * (a * v + b * u) = M * (u + v) := by
    field_simp
    ring
  have spread : M / (a + b) * (a * u + b * v) -
      M / (a + b) * (a * v + b * u) =
      M / (a + b) * (a - b) * (u - v) := by ring
  have lower : 0 ≤ M / (a + b) * (a * v + b * u) :=
    mul_nonneg (div_nonneg mass.le pos.le)
      (add_nonneg (mul_nonneg (weights.1.trans weights.2.le) features.1)
        (mul_nonneg weights.1 (features.1.trans features.2.le)))
  have left := le_abs_self (θ - M * (u + v) / 2)
  have right := neg_le_abs (θ - M * (u + v) / 2)
  have err : 0 ≤ ε := (abs_nonneg _).trans (measured false false)
  refine ⟨by linarith only [lower, right, centered, spread, margin, err], ?_⟩
  intro p
  have h := abs_le.mp (measured p p)
  have l := abs_le.mp (measured p (!p))
  rw [(symmetric M a b u v p).1] at h
  rw [(symmetric M a b u v p).2] at l
  constructor <;> linarith only [left, right, centered, spread, margin, h, l]

end Contrast

/-- At one instant, the threshold comparison lifts to the formal LIF
predicate only with the measured residual threshold and an available winner.
The input here is the complete simultaneous input including other drives. -/
theorem isolated_lif (cfg : LifParams) (s : Bool → NeuronState) (now : SimTime)
    (d : Bool → ℝ) (p : Bool) (θ : ℝ)
    (threshold : ∀ q, effectiveThreshold cfg (s q) - (s q).potential = θ)
    (available : ¬ isRefractory (s p) now) (cross : uniqueCrossing d θ p) :
    willFire cfg (s p) now (d p) ∧ ¬willFire cfg (s (!p)) now (d (!p)) := by
  refine ⟨⟨available, ?_⟩, fun h => ?_⟩
  · linarith only [threshold p, cross.1]
  · linarith only [threshold (!p), cross.2, h.2]

-- Synthetic controls.
-- Different per-cell multipliers can reverse a competition even if the
-- global mass is unchanged. None of the four rescaled contacts exceeds 2.
example :
    let x := mirror 1 0 false
    let strong := mirror 2 2 false
    let weak := mirror 1 (1/2) false
    drive pair weak x < drive pair strong x ∧
    drive pair (projectLinear strong pair (11/4)) x <
      drive pair (projectLinear weak pair (11/4)) x := by
  norm_num [mirror, drive, pair, projectLinear]

-- Clipping breaks even within-cell strict preference. Both originally
-- positive weights saturate at the inherited per-contact cap of 2.
example : (1 : ℝ) < 2 ∧ projectWeight 1 2 = projectWeight 2 2 := by
  norm_num [projectWeight]

-- Identical row masses and positive contacts. The uniform control loses
-- the contrast that drives both targets in the proportional condition.
example : ∀ p, uniqueCrossing (response 3 2 1 1 0 p) (3/2) p ∧
    ¬ uniqueCrossing (fun _ => drive pair (flat pair 3) (mirror 1 0 p)) (3/2) p := by
  intro p
  constructor
  · unfold uniqueCrossing
    rw [(symmetric 3 2 1 1 0 p).1, (symmetric 3 2 1 1 0 p).2]
    norm_num
  · exact tie _ _ _ rfl

-- Even an input exactly sufficient in the standard resting state cannot
-- overcome a refractory block at the same potential.
example :
    let cfg := LifParams.standard
    let rest := NeuronState.rest cfg
    let blocked := { rest with refractoryUntil := 1 }
    willFire cfg rest 0 15 ∧ ¬willFire cfg blocked 0 15 := by
  constructor
  · norm_num [willFire, isRefractory, effectiveThreshold, NeuronState.rest, LifParams.standard]
  · exact willFire_refractory_false (by exact Nat.zero_lt_one)

end
end Research.MotorMass
