module

public import Research.ActionChoice.Current

@[expose] public section

/-! LR-0086. The same incoming stimulus and fatigue trace are held
fixed in the knock-out comparison. These inequalities concern only
the added current, before the next neural response. -/
namespace Research.ActionChoice.Comparison
open Dendrite Current Finset

noncomputable section

variable {I : Type*} [Fintype I]

def extra (q x : I → ℝ) := ∑ i, novel (q i) (x i)
def absent (q x : I → ℝ) := ∑ i, missing (q i) (x i)
def current (e h f a : ℝ) (q x : I → ℝ) := shift e h f (extra q x) (absent q x) a

theorem balance (q x : I → ℝ) :
    extra q x - absent q x = ∑ i, (x i - q i) ∧
    extra q x + absent q x = ∑ i, |x i - q i| := by
  unfold extra absent
  rw [← sum_sub_distrib,← sum_add_distrib]
  exact ⟨sum_congr rfl fun i _ => (signed_error _ _).1,
         sum_congr rfl fun i _ => (signed_error _ _).2.1⟩

theorem exact_match (q : I → ℝ) (e h f a : ℝ) :
    current e h f a q q = -(f*a) := by
  simp [current,extra,absent,shift,novel,missing,sat]

theorem silent_return {q : I → ℝ} (pos : ∀ i, 0 ≤ q i) (e h f a : ℝ) :
    current e h f a q 0 = -h * sat (∑ i, q i) - f*a := by
  have n : extra q 0 = 0 := sum_eq_zero fun i _ => (omission (pos i)).2.1
  have d : absent q 0 = ∑ i, q i := sum_congr rfl fun i _ => (omission (pos i)).1
  simp [current,shift,n,d,sat]

theorem sat_mono {s t : ℝ} (base : 0 ≤ s) (h : s ≤ t) : sat s ≤ sat t := by
  unfold sat
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem higher_expectation {q r x : I → ℝ} {e h : ℝ} (f a : ℝ)
    (exc : 0 ≤ e) (inh : 0 ≤ h) (le : ∀ i, q i ≤ r i) :
    current e h f a r x ≤ current e h f a q x := by
  have n : extra r x ≤ extra q x :=
    sum_le_sum fun i _ => max_le_max (sub_le_sub_left (le i) _) le_rfl
  have d : absent q x ≤ absent r x :=
    sum_le_sum fun i _ => max_le_max (sub_le_sub_right (le i) _) le_rfl
  have inc : sat (extra r x) ≤ sat (extra q x) := sat_mono (sum_nonneg fun _ _ => le_max_right _ _) n
  have dec : sat (absent q x) ≤ sat (absent r x) := sat_mono (sum_nonneg fun _ _ => le_max_right _ _) d
  unfold current shift
  linarith [mul_le_mul_of_nonneg_left inc exc, mul_le_mul_of_nonneg_left dec inh]

theorem blind_upper {q x : I → ℝ} {e h : ℝ} (f a : ℝ)
    (exc : 0 ≤ e) (inh : 0 ≤ h) (pos : ∀ i, 0 ≤ q i) :
    current e h f a q x ≤ current e h f a 0 x :=
  higher_expectation f a exc inh pos

/-- At the given coefficients even a novel return cannot provide a
positive net increment if the already updated adaptation is ≥ 2. -/
theorem adapted_ceiling (q x : I → ℝ) {a : ℝ} (load : 2 ≤ a) :
    current 0.24 0.85 0.12 a q x < 0 := by
  have n : 0 ≤ extra q x := sum_nonneg fun _ _ => le_max_right _ _
  have d : 0 ≤ absent q x := sum_nonneg fun _ _ => le_max_right _ _
  unfold current shift
  linarith [(sat_range n).2, (sat_range d).1]

/-- At least three consecutive copies suffice even at initial load zero. -/
theorem triple_copy (q x : I → ℝ) {a : ℝ} (initial : 0 ≤ a) :
    current 0.24 0.85 0.12 (adapt true (adapt true (adapt true a))) q x < 0 := by
  apply adapted_ceiling
  simp only [adapt,↓reduceIte]
  linarith

end
end Research.ActionChoice.Comparison
