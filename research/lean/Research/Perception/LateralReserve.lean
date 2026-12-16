module

public import Research.Perception.LateralField
public import Research.Perception.RelayTransfer

@[expose] public section

/-! LR-0090-A. Inhibitory load before a decision, at fixed drives.
Labels such as weak and rival specify the external comparison only.
A common magnitude g multiplies each local burden. -/
namespace Research.Perception.LateralReserve

open RelayTransfer LateralField

/-- The nonnegative magnitudes x and y are local inhibition at the
desired and competing positions. Surpluses m and n already include
the threshold and the two respective worst-case input errors. -/
def fits (m n x y g : ℝ) : Prop := 0 ≤ g ∧ g*x ≤ m ∧ n < g*y

variable {m n x y g r a b θ : ℝ}

theorem robust_iff (noise : 0 ≤ r) :
    (0 ≤ g ∧ exclusive (a-g*x) (b-g*y) θ r) ↔
      fits (a-θ-r) (b-θ+r) x y g := by
  rw [robust_cut noise, fits]
  refine and_congr_right fun _ => ?_
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem upper (pos : 0 < x) :
    fits m n x y g ↔ 0 ≤ g ∧ g ≤ m / x ∧ n < g*y := by
  rw [fits,le_div_iff₀ pos]

theorem lower (pos : 0 < y) :
    fits m n x y g ↔ 0 ≤ g ∧ g*x ≤ m ∧ n / y < g := by
  rw [fits,div_lt_iff₀ pos]

/-- Sharp feasibility, including the zero-load cases. A rival that
already stays below threshold permits zero inhibition. -/
theorem feasible (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∃ h, fits m n x y h) ↔
      0 ≤ m ∧ (n < 0 ∨ (0 < y ∧ (x = 0 ∨ x*n < m*y))) := by
  constructor
  · rintro ⟨h,pos,ok,reject⟩
    refine ⟨(mul_nonneg pos hx).trans ok,?_⟩
    by_cases small : n < 0
    · exact Or.inl small
    right
    have py : 0 < y := pos_of_mul_pos_right ((not_lt.mp small).trans_lt reject) pos
    refine ⟨py,?_⟩
    rcases hx.eq_or_lt with zero|px
    · exact Or.inl zero.symm
    right
    calc
      _ < x * (h*y) := mul_lt_mul_of_pos_left reject px
      _ = h*x*y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ok hy
  · rintro ⟨m0,small|⟨py,h⟩⟩
    · exact ⟨0,le_rfl,by simpa using m0,by simpa using small⟩
    by_cases small : n < 0
    · exact ⟨0,le_rfl,by simpa using m0,by simpa using small⟩
    rcases hx.eq_or_lt with zero|px
    · refine ⟨(n+1)/y, div_nonneg (by linarith) py.le,?_,?_⟩
      · simpa [← zero] using m0
      · rw [div_mul_cancel₀ _ py.ne']
        linarith
    · refine ⟨m/x,div_nonneg m0 px.le,(div_mul_cancel₀ _ px.ne').le,?_⟩
      rw [div_mul_eq_mul_div,lt_div_iff₀ px,mul_comm n]
      exact h.resolve_left px.ne'

theorem exact_at_extremes {X Y : ℝ} (upperPresent : 0 ≤ X) :
    (∀ i j : ℝ, 0 ≤ i → i ≤ X → Y ≤ j → fits m n i j g) ↔
      fits m n X Y g := by
  constructor
  · exact fun h => h X Y upperPresent le_rfl le_rfl
  · rintro ⟨pos,ok,reject⟩ i j _ hi hj
    exact ⟨pos,(mul_le_mul_of_nonneg_left hi pos).trans ok,
      reject.trans_le (mul_le_mul_of_nonneg_left hj pos)⟩

theorem weak_impossible (short : m < 0) (hx : 0 ≤ x) : ¬ fits m n x y g := by
  rintro ⟨pos,ok,_⟩
  exact short.not_ge ((mul_nonneg pos hx).trans ok)

theorem lost_weak (excess : m < g*x) : ¬ fits m n x y g :=
  fun h => excess.not_ge h.2.1

theorem blocked_rival (active : 0 ≤ n) : ¬ fits m n x 0 g := by
  intro h
  have wrong := h.2.2
  rw [mul_zero] at wrong
  exact active.not_gt wrong

/-- A rival which could otherwise reach threshold needs an actual
inhibitory contact within both the spatial and temporal window. -/
theorem contact_needed {I : Type*} {pool : Finset I} {events : I → Pulse}
    {delay : I → ℕ} {radius time : ℕ} {q : ℝ}
    (leak : q ∈ Set.Ioc (0:ℝ) 1) (active : 0 ≤ n)
    (ok : fits m n x (load pool events delay q radius time) g) :
    ∃ i ∈ pool, 0 < (events i).charge ∧ visible (events i) radius (delay i) time :=
  (access_iff pool events delay leak).mp
    (pos_of_mul_pos_right (active.trans_lt ok.2.2) ok.1)

theorem matched_burden (stronger : m ≤ n) : ¬ fits m n x x g := by
  rintro ⟨_,ok,reject⟩
  exact reject.not_ge (ok.trans stronger)

/-- Robust selection at an intermediate magnitude, under-rejection
at the smaller value, weak-signal loss at the larger one. -/
theorem middle_only :
    ¬ fits (1/4) (1/5) (1/5) (1/4) (2/5) ∧
    fits (1/4) (1/5) (1/5) (1/4) 1 ∧
    (1/4:ℝ) < (9/5)*(1/5) ∧
    ¬ fits (1/4) (1/5) (1/5) (1/4) (9/5) := by
  norm_num [fits]

/-- Averaging the loads across two probes can conceal incompatible
requirements. Each probe alone permits some magnitude. -/
theorem separate_windows :
    (∃ h, fits 1 1 1 2 h) ∧ (∃ h, fits 1 1 (1/4) 1 h) ∧
    (∃ h, fits 1 1 (5/8) (3/2) h) ∧
    ¬ ∃ h, fits 1 1 1 2 h ∧ fits 1 1 (1/4) 1 h := by
  refine ⟨⟨1,by norm_num [fits]⟩,⟨2,by norm_num [fits]⟩,
    ⟨1,by norm_num [fits]⟩,?_⟩
  rintro ⟨h,⟨_,bound,_⟩,_,_,reject⟩
  linarith

end Research.Perception.LateralReserve
