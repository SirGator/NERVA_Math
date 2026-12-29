module

public import NERVA.Development.LocalTiming

/-!
# Consolidation of contacts at a fixed receiver

The released current of each candidate includes the source polarity.
A missing contact has weight zero. At each test stimulus the presynaptic
currents must be the same for all the snapshots being combined. They
may differ between stimuli. Nothing here assumes successful training.
-/

@[expose] public section

namespace NERVA.Development.LocalConsolidation

open LocalTiming
noncomputable section

variable {n : ℕ}

def mix (η : ℝ) (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  u i + η * (v i - u i)

/-- Use sign +1 for a required response and -1 for a required silence. -/
def margin (s w : Fin n → ℝ) (θ sign : ℝ) : ℝ :=
  sign * residual s w θ

/-- A common factor across both polarities averages the *unrectified*
decision margins, including when a current crosses zero. -/
theorem affine (s u v : Fin n → ℝ) (θ sign η : ℝ) :
    margin s (mix η u v) θ sign =
    (1-η) * margin s u θ sign + η * margin s v θ sign := by
  have h (i : Fin n) : s i * mix η u v i =
      (1-η) * (s i * u i) + η * (s i * v i) := by
    unfold mix
    ring
  unfold margin residual
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- At a positive threshold, testing the rectified signal gives the same
two strict decisions as testing the signed margin. -/
theorem decisions (s w : Fin n → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (θ < max 0 (∑ i, s i * w i) ↔ 0 < margin s w θ 1) ∧
    (max 0 (∑ i, s i * w i) < θ ↔ 0 < margin s w θ (-1)) := by
  simp [margin, residual, lt_max_iff, max_lt_iff, hθ, not_lt.mpr hθ.le,
    sub_pos, neg_sub]

/-- Every common lower bound survives any number of consolidation steps.
Apply this theorem separately at each test stimulus. -/
theorem preserved (s u : Fin n → ℝ) (ws : List (Fin n → ℝ)) (θ sign η m : ℝ)
    (hη : 0 ≤ η) (h1 : η ≤ 1) (hu : m ≤ margin s u θ sign)
    (hs : ∀ w ∈ ws, m ≤ margin s w θ sign) :
    m ≤ margin s (ws.foldl (mix η) u) θ sign := by
  induction ws generalizing u with
  | nil => exact hu
  | cons v vs ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [affine]
      have hv := hs v (by simp)
      calc
        m = (1-η) * m + η * m := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h1))
          (mul_le_mul_of_nonneg_left hv hη)
    · exact fun w h => hs w (List.mem_cons_of_mem _ h)

/-- Exact rescue condition at the experimentally chosen divisor 2. -/
theorem half (s u v : Fin n → ℝ) (θ sign : ℝ) :
    0 < margin s (mix (1/2) u v) θ sign ↔
    -margin s v θ sign < margin s u θ sign := by
  rw [affine]
  constructor <;> intro h <;> linarith

/-- If the final step misses by at least the preceding reserve, a half
update cannot rescue this decision. -/
theorem insufficient {s u v : Fin n → ℝ} {θ sign : ℝ}
    (h : margin s u θ sign ≤ -margin s v θ sign) :
    margin s (mix (1/2) u v) θ sign ≤ 0 := by
  exact not_lt.mp (fun hc => not_lt_of_ge h ((half s u v θ sign).mp hc))

/-- Each endpoint fires at threshold 1/2. If only excitation moves
halfway and inhibition takes its last value, the response is silent.
All four contact magnitudes lie between zero and four. -/
theorem one_sided_failure :
    (1:ℝ)/2 < max 0 (1-0) ∧
    (1:ℝ)/2 < max 0 (4-3) ∧
    (1:ℝ)/2 < max 0 ((1+4)/2 - (0+3)/2) ∧
    max (0:ℝ) ((1+4)/2 - 3) < 1/2 := by
  norm_num [max_def]

end
end NERVA.Development.LocalConsolidation
