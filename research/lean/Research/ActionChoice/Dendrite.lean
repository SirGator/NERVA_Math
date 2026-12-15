module

public import Research.LocalDynamics.Association

@[expose] public section

/-! LR-0086. One receptive contact on one motor cell. q is the
expectation *before* a possible update from the returning stimulus.
The Boolean is a local copy event, never an externally assessed success. -/
namespace Research.ActionChoice.Dendrite
open LocalDynamics.Association

noncomputable section

def update (copy : Bool) (q x : ℝ) := if copy then (7*q+x)/8 else q
def missing (q x : ℝ) := max (q-x) 0
def novel (q x : ℝ) := max (x-q) 0

theorem absent_copy (q x : ℝ) : update false q x = q := rfl

theorem as_mix (q x : ℝ) : update true q x = mix (7/8) q x := by
  simp only [update, ↓reduceIte, mix]
  ring

theorem bounded {q x : ℝ} (copy : Bool) (prior : q ∈ Set.Icc (0:ℝ) 1)
    (signal : x ∈ Set.Icc (0:ℝ) 1) : update copy q x ∈ Set.Icc (0:ℝ) 1 := by
  cases copy
  · exact prior
  · rw [as_mix]
    exact invariant (by norm_num) prior signal

theorem fixed_iff (q x : ℝ) : update true q x = q ↔ x = q := by
  simp only [update, ↓reduceIte]
  constructor <;> intro h <;> linarith

theorem after_update (q x : ℝ) :
    missing (update true q x) x = 7/8 * missing q x ∧
    novel (update true q x) x = 7/8 * novel q x := by
  simp only [update, ↓reduceIte, missing, novel]
  rcases le_total x q with h|h
  · rw [max_eq_left (by linarith : 0 ≤ (7*q+x)/8-x), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (by linarith : x-(7*q+x)/8 ≤ 0), max_eq_right (sub_nonpos.mpr h)]
    constructor <;> ring
  · rw [max_eq_right (by linarith : (7*q+x)/8-x ≤ 0), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (by linarith : 0 ≤ x-(7*q+x)/8), max_eq_left (sub_nonneg.mpr h)]
    constructor <;> ring

/-- Only counted copy events matter for a constant return at this contact.
Elapsed time by itself does not change q in this recurrence. -/
def repeatUpdates (x q : ℝ) : List Bool → ℝ
  | [] => q
  | c :: tail => repeatUpdates x (update c q x) tail

theorem copy_count (x q : ℝ) (cs : List Bool) :
    repeatUpdates x q cs = x + (7/8:ℝ)^(cs.count true) * (q-x) := by
  induction cs generalizing q with
  | nil => simp [repeatUpdates]
  | cons c cs ih =>
    cases c <;> simp [repeatUpdates, ih, update, pow_succ]
    ring

theorem alternating_order :
    update true (update true 0 0) 1 - update true (update true 0 1) 0 = 1/64 := by
  norm_num [update]

theorem signed_error (q x : ℝ) :
    novel q x - missing q x = x-q ∧
    novel q x + missing q x = |x-q| ∧ novel q x * missing q x = 0 := by
  rcases le_total q x with h|h
  · simp [missing,novel,sub_nonneg.mpr h,sub_nonpos.mpr h,abs_of_nonneg]
  · simp [missing,novel,sub_nonpos.mpr h,sub_nonneg.mpr h,abs_of_nonpos,neg_sub]

theorem omission {q : ℝ} (prior : 0 ≤ q) :
    missing q 0 = q ∧ novel q 0 = 0 ∧ update true q 0 = 7/8*q := by
  simp [missing,novel,prior,update]
  ring

theorem no_expectation : missing 0 0 = 0 ∧ novel 0 0 = 0 := by simp [missing,novel]

theorem novelty_after_silence (n : ℕ) :
    novel (trace (7/8) 1 0 n) 1 = 1 - (7/8:ℝ)^n := by
  rw [retention,novel,max_eq_left]
  exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

end
end Research.ActionChoice.Dendrite
