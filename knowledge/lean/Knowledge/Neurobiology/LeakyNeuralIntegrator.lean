import Mathlib

/-!
# Accumulating input versus leaking stored state

Sources / inspiration: MATHLIB, LINE-ATTRACTOR.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.LeakyNeuralIntegrator

noncomputable section

def step (q x u : ℝ) := q*x+u
def run (q x : ℝ) : List ℝ → ℝ
  | [] => x
  | u::us => run q (step q x u) us
theorem two_inputs (q x a b : ℝ) : run q x [a,b]=q^2*x+q*a+b := by simp [run,step]; ring
theorem order_effect (q x a b : ℝ) : run q x [a,b]-run q x [b,a]=(q-1)*(a-b) := by rw [two_inputs,two_inputs]; ring
theorem perfect_integrator (x : ℝ) (us : List ℝ) : run 1 x us=x+us.sum := by
  induction us generalizing x with
  | nil => simp [run]
  | cons u us ih => simp [run,ih,step]; ring

end

end Knowledge.Neurobiology.LeakyNeuralIntegrator
