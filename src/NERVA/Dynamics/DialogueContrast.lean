module

public import NERVA.Dynamics.InstructionChoice
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Comparing matched replies to the same letter pair

At a given turn fix a candidate order. Use the first candidate logit
minus the second candidate logit, and list the four directives as
give first, give second, omit first, omit second. Either two trajectories
differ in the verb or they differ in the rank. The sum of both assignment
margins is the same. Their spread controls the sum of the two logistic
losses. The statements are about real scores before a training update.
-/

@[expose] public section
namespace NERVA.Dynamics.DialogueContrast
noncomputable section

open NERVA.Dynamics.ContextBinding
open NERVA.Dynamics.InstructionChoice

def cost (τ x y : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-x / τ)) + Real.log (1 + Real.exp (-y / τ))

private theorem product_eq (τ x y : ℝ) :
    (1 + Real.exp (-x / τ)) * (1 + Real.exp (-y / τ)) =
      (1 + Real.exp (-(x+y) / τ)) +
        2 * Real.exp (-(x+y) / (2*τ)) * Real.cosh ((x-y) / (2*τ)) := by
  rw [Real.cosh_eq]
  have total : Real.exp (-(x+y) / τ) = Real.exp (-x / τ) * Real.exp (-y / τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have pos : Real.exp (-(x+y) / (2*τ)) * Real.exp ((x-y) / (2*τ)) =
      Real.exp (-y / τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have neg : Real.exp (-(x+y) / (2*τ)) * Real.exp (-((x-y) / (2*τ))) =
      Real.exp (-x / τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [total]
  linarith

/-- At fixed total margin a tighter pair is precisely the cheaper pair. -/
theorem cost_le_iff {τ a b c d : ℝ} (hτ : 0 < τ) (h : a+b = c+d) :
    cost τ a b ≤ cost τ c d ↔ |a-b| ≤ |c-d| := by
  have ht : 0 < 2*τ := by positivity
  unfold cost
  rw [← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity),
      Real.log_le_log_iff (by positivity) (by positivity),
      product_eq, product_eq, h, add_le_add_iff_left,
      mul_le_mul_iff_right₀ (by positivity), Real.cosh_le_cosh, abs_div, abs_div,
      div_le_div_iff_of_pos_right (abs_pos.mpr ht.ne')]

def verbs (τ a b c d : ℝ) : ℝ := cost τ (a-c) (d-b)
def ranks (τ a b c d : ℝ) : ℝ := cost τ (a-b) (d-c)

theorem shared_total (a b c d : ℝ) :
    (a-c)+(d-b) = interaction a b c d ∧ (a-b)+(d-c) = interaction a b c d := by
  unfold interaction
  constructor <;> ring

/-- At fixed outputs, a smaller verb loss is equivalent (up to ties)
to a smaller absolute main effect of the verb on the raw score. -/
theorem pairing_iff {τ : ℝ} (hτ : 0 < τ) (a b c d : ℝ) :
    verbs τ a b c d ≤ ranks τ a b c d ↔ |a+b-c-d| ≤ |a+c-b-d| := by
  unfold verbs ranks
  rw [cost_le_iff hτ (by ring : a-c+(d-b) = a-b+(d-c)),
      show a-c-(d-b) = a+b-c-d by ring,
      show a-b-(d-c) = a+c-b-d by ring]

/-- Orient the gaps by stimulus order. The sum over both orders recovers
the previously defined three-factor effect. -/
theorem both_orders (x : Table) :
    let margin := fun k => (x false false k - x true false k) +
      (x true true k - x false true k)
    margin false - margin true = 8 * effect x := by
  simp only [effect, square, interaction]
  ring

/-- An offset favouring one fixed letter cancels in both pairings. -/
theorem invariant (τ a b c d z : ℝ) :
    verbs τ (a+z) (b+z) (c+z) (d+z) = verbs τ a b c d ∧
    ranks τ (a+z) (b+z) (c+z) (d+z) = ranks τ a b c d := by
  simp [verbs, ranks]

/-- All four assignment margins can be arbitrarily large while one
individual request still favours the wrong letter. -/
theorem cannot_replace_supervision (m : ℝ) (hm : 0 < m) :
    ∃ a b c d : ℝ, m ≤ a-c ∧ m ≤ d-b ∧ m ≤ a-b ∧ m ≤ d-c ∧ 0 < b := by
  exact ⟨2*m, m, -m, 2*m, by linarith, by linarith, by linarith, by linarith, hm⟩

end
end NERVA.Dynamics.DialogueContrast
