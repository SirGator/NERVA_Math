module

public import Research.ActionChoice.Dendrite

@[expose] public section

/-! LR-0086. A scalar comparison for one motor compartment. We separate
the two rectified input sums and the local usage trace. The net change
is an additive comparison, not a simulator or an action selector. -/
namespace Research.ActionChoice.Current
open LocalDynamics.Association Dendrite

noncomputable section

def adapt (copy : Bool) (a : ℝ) := 3/4*a + if copy then 1 else 0
def sat (s : ℝ) := s/(1+s)
def shift (exc inh fatigue n d a : ℝ) := exc*sat n - inh*sat d - fatigue*a

theorem adapt_bound (copy : Bool) {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 4) :
    adapt copy a ∈ Set.Icc (0:ℝ) 4 := by
  rcases h with ⟨lo,hi⟩
  cases copy <;> simp only [adapt, Set.mem_Icc, ↓reduceIte, Bool.false_eq_true] <;>
    constructor <;> linarith

theorem recovery (a : ℝ) : adapt false a = 3/4*a := by simp [adapt]

theorem copy_load (a : ℝ) : adapt true a = mix (3/4) a 4 := by
  simp [adapt,mix]
  ring

theorem repeated_load (n : ℕ) :
    trace (3/4) 0 4 n = 4*(1-(3/4:ℝ)^n) := by
  rw [closed]
  ring

theorem load_order (a : ℝ) :
    adapt true (adapt false a) - adapt false (adapt true a) = 1/4 := by
  simp [adapt]
  ring

theorem sat_range {s : ℝ} (h : 0 ≤ s) : sat s ∈ Set.Ico (0:ℝ) 1 := by
  have pos : 0 < 1+s := by linarith
  exact ⟨div_nonneg h pos.le, (div_lt_one pos).mpr (by linarith)⟩

theorem sat_gain {s z : ℝ} (base : 0 ≤ s) (added : 0 ≤ z) :
    sat (s+z) - sat s = z/((1+s)*(1+s+z)) := by
  have a : 0 < 1+s := by linarith
  have b : 0 < 1+s+z := by linarith
  unfold sat
  rw [← add_assoc]
  field_simp
  ring

theorem decreasing_gain {s t z : ℝ} (base : 0 ≤ s) (larger : s < t)
    (added : 0 < z) : sat (t+z) - sat t < sat (s+z) - sat s := by
  rw [sat_gain (base.trans larger.le) added.le,sat_gain base added.le]
  exact div_lt_div_of_pos_left added (by positivity)
    (by nlinarith [sq_lt_sq₀ base (base.trans larger.le) |>.mpr larger, mul_pos (sub_pos.mpr larger) added])

theorem envelope {e i f n d a : ℝ} (exc : 0 ≤ e) (inh : 0 ≤ i) (fatigue : 0 ≤ f)
    (fresh : 0 ≤ n) (lack : 0 ≤ d) (load : a ∈ Set.Icc (0:ℝ) 4) :
    shift e i f n d a ∈ Set.Icc (-i-4*f) e := by
  unfold shift
  have h := sat_range fresh
  have k := sat_range lack
  constructor <;> nlinarith [mul_nonneg exc h.1, mul_nonneg inh k.1,
    mul_le_of_le_one_right exc h.2.le, mul_le_of_le_one_right inh k.2.le,
    mul_nonneg fatigue load.1, mul_le_mul_of_nonneg_left load.2 fatigue]

theorem silent_inhibition {i f d a : ℝ} (e : ℝ) (inh : 0 < i)
    (fatigue : 0 ≤ f) (expected : 0 < d) (load : 0 ≤ a) :
    shift e i f 0 d a < 0 := by
  have neg : 0 < i*sat d := mul_pos inh (by unfold sat; positivity)
  have no : sat 0 = 0 := by simp [sat]
  rw [shift,no]
  linarith [mul_nonneg fatigue load]

theorem surprise_blocked {e f n a : ℝ} (i : ℝ) (exc : 0 ≤ e)
    (fresh : 0 ≤ n) (strong : e ≤ f*a) :
    shift e i f n 0 a ≤ 0 := by
  have no : sat 0 = 0 := by simp [sat]
  rw [shift,no]
  linarith [mul_le_of_le_one_right exc (sat_range fresh).2.le]

theorem spatial_swap {e i : ℝ} (weaker : e < i) (f : ℝ) :
    let n := novel 1 0 + novel 0 1
    let d := missing 1 0 + missing 0 1
    n = d ∧ shift e i f n d 0 < shift e i f 0 0 0 := by
  norm_num [shift,novel,missing,sat]
  linarith

/-- In a static threshold readout even a strictly negative shift may be
insufficient to change the observed bit. -/
theorem suppressed_iff (drive change threshold : ℝ) :
    threshold ≤ drive ∧ drive + change < threshold ↔
      0 ≤ drive-threshold ∧ drive-threshold < -change := by
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem unchanged_choice :
    shift 1 2 1 0 1 1 < 0 ∧ (1:ℝ) ≤ 4 + shift 1 2 1 0 1 1 := by
  norm_num [shift,sat]

end
end Research.ActionChoice.Current
