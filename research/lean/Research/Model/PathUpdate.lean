import Research.Model.RoleFeedback

/-! Exact arithmetic for one update of the contact pairs used in two
complete paths. The encoder fixes the features before the update. -/
namespace Research.PathUpdate

abbrev Vec (n : ℕ) := Fin n → ℚ

variable {n : ℕ}

def dot (u v : Vec n) : ℚ := ∑ i, u i * v i

def energy (u : Vec n) := dot u u

def change (w d : Vec n) (s : ℚ) : Vec n := fun i => w i + s * d i

/-- g is the requested extra advantage, e the squared length of the
difference of the two vectors of contact counts. -/
def rate (g e : ℚ) := min 1 (g/e)

theorem score_difference (w a b : Vec n) : dot w a - dot w b = dot w (fun i => a i - b i) := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

theorem response (w d v : Vec n) (s : ℚ) :
    dot (change w d s) v = dot w v + s * dot d v := by
  simp [dot,change,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem nonnegative (d : Vec n) : 0 ≤ energy d := by
  unfold energy dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (d i)

theorem cancelled (d : Vec n) : energy d = 0 ↔ ∀ i, d i = 0 := by
  constructor
  · intro h i
    have le : d i * d i ≤ energy d :=
      Finset.single_le_sum (f := fun j => d j * d j)
        (fun j _ => mul_self_nonneg (d j)) (Finset.mem_univ i)
    nlinarith
  · intro h
    simp [energy,dot,h]

theorem bounded (g : ℚ) (hg : 0 ≤ g) (d : Vec n) :
    0 ≤ rate g (energy d) ∧ rate g (energy d) ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg hg (nonnegative d)),min_le_left _ _⟩

theorem achieved (w d : Vec n) (g : ℚ) (hg : 0 ≤ g) :
    dot (change w d (rate g (energy d))) d = dot w d + min g (energy d) := by
  rw [response]
  unfold rate
  change dot w d + min 1 (g / energy d) * energy d = _
  rcases (nonnegative d).eq_or_lt with he | hp
  · rw [← he,min_eq_right hg,mul_zero]
  · by_cases h : g ≤ energy d
    · rw [min_eq_left h,min_eq_right ((div_le_one hp).mpr h),div_mul_cancel₀ _ hp.ne']
    · rw [min_eq_right (not_le.mp h).le,min_eq_left ((one_le_div hp).mpr (not_le.mp h).le),one_mul]

theorem closes_iff (w d : Vec n) (g : ℚ) (hg : 0 ≤ g) :
    dot w d + g ≤ dot (change w d (rate g (energy d))) d ↔ g ≤ energy d := by
  rw [achieved w d g hg]
  simp

theorem untouched (w d v : Vec n) (s : ℚ) (orthogonal : dot d v = 0) :
    dot (change w d s) v = dot w v := by
  rw [response,orthogonal,mul_zero,add_zero]

theorem interference (w d v : Vec n) (s : ℚ) (pos : 0 < s) :
    dot (change w d s) v < dot w v ↔ dot d v < 0 := by
  rw [response,add_lt_iff_neg_left]
  constructor
  · intro h
    by_contra! q
    exact (not_lt_of_ge (mul_nonneg pos.le q)) h
  · exact mul_neg_of_pos_of_neg pos

/-- Among adjustments v reaching the same gap g, the uncapped
update minimizes the total squared change of the contacts. -/
theorem closest (d v : Vec n) (g : ℚ) (hg : 0 ≤ g)
    (room : g ≤ energy d) (covers : g ≤ dot v d) :
    energy (fun i => rate g (energy d) * d i) ≤ energy v := by
  let s := rate g (energy d)
  have nonneg : 0 ≤ s := (bounded g hg d).1
  have reaches : s * energy d = g := by
    rcases (nonnegative d).eq_or_lt with he | hp
    · have h : g = 0 := by linarith
      rw [← he,mul_zero,h]
    · unfold s rate
      rw [min_eq_right ((div_le_one hp).mpr room),div_mul_cancel₀ _ hp.ne']
  have comp : s * (s * energy d) ≤ s * dot v d :=
    mul_le_mul_of_nonneg_left (le_trans reaches.le covers) nonneg
  have norm : energy (fun i => s * d i) = s * (s * energy d) := by
    simp only [energy,dot,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have bound : 2 * (s * dot v d) ≤ energy v + s * (s * energy d) := by
    simp only [energy,dot,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (v i - s * d i)]
  change energy (fun i => s * d i) ≤ energy v
  rw [norm]
  linarith

end Research.PathUpdate
