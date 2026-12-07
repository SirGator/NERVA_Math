import Mathlib

/-!
# Mode-specific input and retention in a linear system

Sources / inspiration: MATHLIB, NERVA-HORIZON.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.CompetingModes

def update (a b u v x y : ℝ) : ℝ × ℝ := (a*x+b*y+u,b*x+a*y+v)
theorem common_mode (a b u v x y : ℝ) : (update a b u v x y).1+(update a b u v x y).2 = (a+b)*(x+y)+u+v := by unfold update; ring
theorem differential_mode (a b u v x y : ℝ) : (update a b u v x y).1-(update a b u v x y).2 = (a-b)*(x-y)+u-v := by unfold update; ring
theorem common_input_preserves_difference (a b u x y : ℝ) (h : a-b=1) : (update a b u u x y).1-(update a b u u x y).2=x-y := by rw [differential_mode,h]; ring
theorem opposing_inputs_preserve_sum (a b u x y : ℝ) (h : a+b=1) : (update a b u (-u) x y).1+(update a b u (-u) x y).2=x+y := by rw [common_mode,h]; ring
def SelectiveControlTarget (a b : ℝ) : Prop := |a+b| < 1 ∧ a-b=1

end Knowledge.Mathematics.CompetingModes
