module

public import NERVA.Dynamics.CellUpdate

/-!
# Retaining and replacing an instruction

The only external difference can be the order of two cues. A block
may include intervening tasks and feedback from the network itself.
The scalar calculation applies only under its stated restrictions on
cell updates. It is not a reduction of arbitrary recurrent graphs.
-/

@[expose] public section
namespace NERVA.Dynamics.RuleOrder
noncomputable section

variable {S A : Type*}

/-- Deterministic processing of a common sequence, including any feedback
which is a function of the current state and the current question. -/
def follow (step : S → A → S) (x : S) (qs : List A) : S := qs.foldl step x

/-- At every boundary of an identical continuation, a different final
choice requires different internal states. Equality of earlier *outputs*
does not imply equality of states. -/
theorem distinguish_at_cut {Y : Type*} (step : S → A → S) (read : S → Y)
    (x y : S) (pre post : List A)
    (apart : read (follow step x (pre ++ post)) ≠ read (follow step y (pre ++ post))) :
    follow step x pre ≠ follow step y pre := by
  intro same
  apply apart
  unfold follow at *
  rw [List.foldl_append, List.foldl_append, same]

/-- If the blocks have the same stimuli apart from the cue, a representation
which just accumulates their unordered effects cannot implement latest-cue
priority. No assumption of linear dynamics or of a particular cell type. -/
theorem order_required {Y : Type*} (first second : S → S)
    (suffix : S → Y) (x : S) (a b : Y) (ne : a ≠ b)
    (left : suffix (first (second x)) = a) (right : suffix (second (first x)) = b) :
    first (second x) ≠ second (first x) := by
  intro eq
  exact ne (left.symm.trans ((congrArg suffix eq).trans right))

/-- Lower bound on the distance required immediately after the cue blocks.
Only the two realized trajectories must satisfy the one-step estimate. -/
theorem order_budget (d : S → S → ℝ) (score : S → ℝ)
    (x y : ℕ → S) (n : ℕ) {ρ L m : ℝ} (hr : 0 ≤ ρ) (hL : 0 ≤ L)
    (retain : ∀ i < n, d (x (i+1)) (y (i+1)) ≤ ρ * d (x i) (y i))
    (read : score (x n) - score (y n) ≤ L * d (x n) (y n))
    (one : m ≤ score (x n)) (two : score (y n) ≤ -m) :
    2*m ≤ L * (ρ^n * d (x 0) (y 0)) := by
  have bound : ∀ i ≤ n, d (x i) (y i) ≤ ρ^i * d (x 0) (y 0) := by
    intro i
    induction i with
    | zero =>
      intro
      simp
    | succ i ih =>
      intro hi
      rw [pow_succ', mul_assoc]
      exact (retain i hi).trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi)) hr)
  have diff : 2*m ≤ score (x n) - score (y n) := by linarith
  exact diff.trans (read.trans (mul_le_mul_of_nonneg_left (bound n le_rfl) hL))

/-- Existing convex update with the update fraction and candidate exposed. -/
def blend (u target x : ℝ) : ℝ := (1-u)*x + u*target

theorem cell_update (r a c m b z x : ℝ) :
    CellUpdate.step r a c m b z x =
      blend (CellUpdate.fraction r a c z x) (CellUpdate.candidate m b z x) x := rfl

/-- In a submodel with one fraction per cue independent of order,
sensitivity to cue order is bilinear in the two fractions. -/
theorem order_gap (u v p q x : ℝ) :
    blend u p (blend v q x) - blend v q (blend u p x) = u*v*(p-q) := by
  unfold blend
  ring

/-- Subsequent steps have a common retention and a common sequence of
additive drives. The latter can vary with time. -/
def drift (ρ : ℝ) (drive : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => ρ * drift ρ drive x n + drive n

theorem drift_eq (ρ : ℝ) (drive : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    drift ρ drive x n = ρ^n * x + drift ρ drive 0 n := by
  induction n with
  | zero => simp [drift]
  | succ n ih =>
    rw [drift, drift, ih, pow_succ]
    ring

/-- For opposite candidates and equal fractions, both orders have margin
at least m exactly when the order-dependent part pays for the margin and
the absolute common drift, including the remaining initial condition. -/
theorem latest_iff (u p x ρ m : ℝ) (drive : ℕ → ℝ) (n : ℕ) :
    (m ≤ drift ρ drive (blend u p (blend u (-p) x)) n ∧
     drift ρ drive (blend u (-p) (blend u p x)) n ≤ -m) ↔
    |ρ^n * (1-u)^2 * x + drift ρ drive 0 n| + m ≤ ρ^n * u^2 * p := by
  rw [drift_eq ρ drive (blend u p _), drift_eq ρ drive (blend u (-p) _)]
  conv_rhs => rw [← le_sub_iff_add_le, abs_le]
  unfold blend
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

end
end NERVA.Dynamics.RuleOrder
