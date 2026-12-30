module

public import NERVA.Dynamics.CellPersistence

/-!
# Finite retention under bounded perturbations

An invariant interval can fail while a trajectory stays distinguishable
for many updates. The bound below treats the gate as part of the dynamics.
It applies on a finite prefix, with no hypothesis about later activity.
-/

@[expose] public section
namespace NERVA.Dynamics.CellUpdate.Persistence
open Real
noncomputable section

variable {m b r a c z lo hi p x L ρ : ℝ}

/-- Lower envelope for the old-state contribution on a high-activity interval. -/
theorem one_step_floor (hr : r ≤ 0) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hx : p ≤ x) (hlo : lo ≤ z) (hhi : z ≤ hi)
    (hL : L ≤ p) (hcan : L ≤ candidate m b lo p)
    (hρ : ρ ≤ 1 - fraction r a c hi p) :
    L + ρ * (x - L) ≤ step r a c m b z x := by
  have hc : L ≤ candidate m b z x := by
    refine hcan.trans (CellSelectivity.tanh_increasing.monotone ?_)
    exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hx hm) hlo) b
  have hu : fraction r a c z x ≤ fraction r a c hi p := by
    apply sigmoid_monotone
    exact add_le_add_left (add_le_add (mul_le_mul_of_nonpos_left hx hr)
      (mul_le_mul_of_nonneg_left hhi ha)) c
  have hp := mul_le_mul_of_nonneg_right
    (hρ.trans (sub_le_sub_left hu 1)) (sub_nonneg.mpr (hL.trans hx))
  have hv := mul_le_mul_of_nonneg_left hc (show 0 ≤ fraction r a c z x from sigmoid_nonneg _)
  unfold step
  linarith

/-- It suffices to check a single inequality at the requested horizon.
The induction proves that the interval needed by `one_step_floor`
has never been left in the meantime. -/
theorem finite_floor (hr : r ≤ 0) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hL : L ≤ p) (hcan : L ≤ candidate m b lo p) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 - fraction r a c hi p)
    (X u : ℕ → ℝ) (N : ℕ) (hstart : p ≤ X 0)
    (hX : ∀ i < N, X (i+1) = step r a c m b (u i) (X i))
    (bounds : ∀ i < N, lo ≤ u i ∧ u i ≤ hi)
    (test : p ≤ L + ρ ^ N * (X 0 - L)) :
    ∀ n ≤ N, p ≤ L + ρ ^ n * (X 0 - L) ∧ L + ρ ^ n * (X 0 - L) ≤ X n := by
  have hρ1 : ρ ≤ 1 := hρ.trans (sub_le_self _ (sigmoid_nonneg _))
  have safe : ∀ n ≤ N, p ≤ L + ρ ^ n * (X 0 - L) := by
    intro n hn
    apply test.trans
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hρ0 hρ1 hn) (sub_nonneg.mpr (hL.trans hstart))) L
  intro n hn
  refine ⟨safe n hn, ?_⟩
  induction n with
  | zero => simp
  | succ i ih =>
    have hlt : i < N := hn
    have hiN := hlt.le
    have prior := ih hiN
    rw [hX i hlt, pow_succ]
    have z := bounds i hlt
    refine le_trans ?_ (one_step_floor hr ha hm ((safe i hiN).trans prior) z.1 z.2 hL hcan hρ)
    linarith [mul_le_mul_of_nonneg_left prior hρ0]

/-- An upper-bounded competing trajectory and a finite retained pulse
give a guaranteed separation through every step of the interval. -/
theorem finite_gap {q : ℝ} (hr : r ≤ 0) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hL : L ≤ p) (hcan : L ≤ candidate m b lo p)
    (down : candidate m b hi q ≤ q)
    (X Y u v : ℕ → ℝ) (N : ℕ) (hstart : p ≤ X 0) (hlow : Y 0 ≤ q)
    (hX : ∀ i < N, X (i+1) = step r a c m b (u i) (X i))
    (hY : ∀ i < N, Y (i+1) = step r a c m b (v i) (Y i))
    (bounds : ∀ i < N, lo ≤ u i ∧ u i ≤ hi) (hv : ∀ i < N, v i ≤ hi)
    (test : p ≤ L + (1 - fraction r a c hi p) ^ N * (X 0 - L)) :
    ∀ n ≤ N, p - q ≤ X n - Y n := by
  intro n hn
  have h := finite_floor hr ha hm hL hcan (sub_nonneg.mpr (sigmoid_le_one _))
    le_rfl X u N hstart hX bounds test n hn
  apply sub_le_sub (h.1.trans h.2)
  clear h
  induction n with
  | zero => exact hlow
  | succ i ih =>
    have hlt : i < N := hn
    rw [hY i hlt]
    exact upper r a c hm (ih hlt.le) (hv i hlt) down

end
end NERVA.Dynamics.CellUpdate.Persistence
