import Mathlib

/-!
# Local fluxes and conservation in a three-node closed ring

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Emergence.ConservationTransport

noncomputable section

def step (x y z a b c : ℝ) : ℝ × ℝ × ℝ := (x-a+c,y-b+a,z-c+b)
def mass (s : ℝ × ℝ × ℝ) := s.1+s.2.1+s.2.2
theorem total_conserved (x y z a b c : ℝ) : mass (step x y z a b c)=x+y+z := by unfold mass step; ring
theorem local_change_nonzero (x y z a b c : ℝ) (h : a≠c) : (step x y z a b c).1≠x := by unfold step; intro he; apply h; linarith
theorem uniform_flux_stationary (x y z a : ℝ) : step x y z a a a=(x,y,z) := by simp [step,sub_add_cancel]

end

end Knowledge.Emergence.ConservationTransport
