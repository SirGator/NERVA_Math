import Mathlib

/-!
# Signed currents, cancellation and balanced activity limits

Sources / inspiration: MATHLIB, INHIBITION, ZENKE.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.ExcitatoryInhibitoryBalance

def netDrive (exc inh bias : ℝ) : ℝ := exc-inh+bias
def Balanced (exc inh : ℝ) (ε : ℝ) : Prop := |exc-inh| ≤ ε
def inhibitoryStep (η w rate target : ℝ) : ℝ := w+η*(rate-target)
theorem common_drive_cancels (a b c bias : ℝ) : netDrive (a+c) (b+c) bias=netDrive a b bias := by unfold netDrive; ring
theorem balanced_bounds (exc inh bias ε : ℝ) (h : Balanced exc inh ε) : bias-ε ≤ netDrive exc inh bias ∧ netDrive exc inh bias ≤ bias+ε := by unfold Balanced at h; unfold netDrive; rcases abs_le.mp h with ⟨h1,h2⟩; constructor <;> linarith
theorem inhibition_decreases_drive (a b c bias : ℝ) (h : b≤c) : netDrive a c bias≤netDrive a b bias := by unfold netDrive; linarith
theorem inhibitory_error_zero (η w target : ℝ) : inhibitoryStep η w target target=w := by simp [inhibitoryStep]
def BalancedSelectivityTarget (exc inh : X → ℝ) (a b : X) (ε gap : ℝ) : Prop := (∀ x, Balanced (exc x) (inh x) ε) ∧ gap ≤ |netDrive (exc a) (inh a) 0-netDrive (exc b) (inh b) 0|

end Knowledge.Neurobiology.ExcitatoryInhibitoryBalance
