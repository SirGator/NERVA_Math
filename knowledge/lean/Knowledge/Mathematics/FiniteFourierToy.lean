import Mathlib

/-!
# Two-bin transform: DC component and alternating component

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.FiniteFourierToy

noncomputable section

def encode (x : ℝ × ℝ) : ℝ × ℝ := (x.1+x.2,x.1-x.2)
def decode (z : ℝ × ℝ) : ℝ × ℝ := ((z.1+z.2)/2,(z.1-z.2)/2)
theorem inverse (x : ℝ × ℝ) : decode (encode x)=x := by rcases x with ⟨a,b⟩; apply Prod.ext <;> simp [encode,decode] <;> ring
theorem energy (x : ℝ × ℝ) : (encode x).1^2+(encode x).2^2=2*(x.1^2+x.2^2) := by unfold encode; ring
theorem alternating_sign (x : ℝ × ℝ) : (encode (x.2,x.1)).2= -(encode x).2 := by unfold encode; ring
theorem dc_invariant_swap (x : ℝ × ℝ) : (encode (x.2,x.1)).1=(encode x).1 := by unfold encode; ring

end

end Knowledge.Mathematics.FiniteFourierToy
