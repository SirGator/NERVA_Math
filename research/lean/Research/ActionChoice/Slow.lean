module

public import Research.ActionChoice.Comparison

@[expose] public section

/-! LR-0086. The calibrated local inhibitory trace receives zero
when the motor has no copy. z is the old trace, a the *new* use load.
d and n are already gated by the presence of the copy. -/
namespace Research.ActionChoice.Slow
open Current Comparison LocalDynamics.Association Finset

noncomputable section

def next (z d : ℝ) := mix (7/8) z (sat d)
def total (a z n d : ℝ) := shift 0.24 0.85 0.12 n d a - 1.6*next z d

theorem slow_bound {z d : ℝ} (old : z ∈ Set.Icc (0:ℝ) 1) (pos : 0 ≤ d) :
    next z d ∈ Set.Icc (0:ℝ) 1 :=
  invariant (by norm_num) old ⟨(sat_range pos).1,(sat_range pos).2.le⟩

theorem effective (a z n d : ℝ) :
    total a z n d = 0.24*sat n - 1.05*sat d - 0.12*a - 1.4*z := by
  unfold total shift next mix
  ring

theorem no_copy (a z : ℝ) :
    next z 0 = 7/8*z ∧ total (adapt false a) z 0 0 = -0.09*a - 1.4*z := by
  rw [effective, recovery]
  norm_num [next, mix, sat]
  ring

theorem persistence (z : ℝ) (k : ℕ) :
    trace (7/8) z (sat 0) k = (7/8:ℝ)^k * z := by simp [closed,sat]

theorem weakened {a z n d : ℝ} (old : 0 ≤ z) (pos : 0 ≤ d) :
    total a z n d ≤ shift 0.24 0.85 0.12 n d a := by
  unfold total next mix
  linarith [(sat_range pos).1]

theorem current_range {a z n d : ℝ} (load : a ∈ Set.Icc (1:ℝ) 4)
    (old : z ∈ Set.Icc (0:ℝ) 1) (fresh : 0 ≤ n) (lack : 0 ≤ d) :
    total a z n d ∈ Set.Ioo (-2.93:ℝ) 0.12 := by
  rw [effective]
  have h := sat_range fresh
  have k := sat_range lack
  constructor <;> linarith [old.1,old.2,load.1,load.2,h.1,h.2,k.1,k.2]

variable {I : Type*} [Fintype I]

theorem fresh_upper (a z : ℝ) {q x : I → ℝ} (pos : ∀ i, 0 ≤ q i) :
    total a z (extra q x) (absent q x) ≤ total a z (extra 0 x) (absent 0 x) := by
  rw [effective,effective]
  have h := blind_upper (x := x) 0.12 a (by norm_num : (0:ℝ) ≤ 0.24)
    (by norm_num : (0:ℝ) ≤ 1.05) pos
  unfold current shift at h
  linarith

theorem equal_mass {q r x : I → ℝ} (same : ∑ i, q i = ∑ i, r i) :
    extra r x - extra q x = absent r x - absent q x := by
  have a := (balance q x).1
  have b := (balance r x).1
  rw [sum_sub_distrib,same] at a
  rw [sum_sub_distrib] at b
  linarith

theorem blank_rotation (a z : ℝ) {q r : I → ℝ} (pq : ∀ i, 0 ≤ q i) (pr : ∀ i, 0 ≤ r i)
    (same : ∑ i, q i = ∑ i, r i) :
    total a z (extra q 0) (absent q 0) = total a z (extra r 0) (absent r 0) := by
  rw [effective,effective]
  have h := silent_return pq 0.24 1.05 0.12 a
  rw [same, ← silent_return pr 0.24 1.05 0.12 a] at h
  unfold current shift at h
  linarith

/-- Two possible sum pairs after losing one unit of spatial overlap.
The sign depends on how saturated the missing component already was. -/
theorem rotation_reversal (a z : ℝ) :
    total a z 1 1 < total a z 0 0 ∧ total a z 0 16 < total a z 1 17 := by
  simp only [effective]
  constructor <;> norm_num [sat]
  linarith

end
end Research.ActionChoice.Slow
