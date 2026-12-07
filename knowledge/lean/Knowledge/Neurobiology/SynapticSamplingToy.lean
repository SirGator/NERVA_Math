import Mathlib
import Knowledge.Mathematics.DetailedBalance

/-!
# Minimal local two-state sampling rule, not a reconstruction of Bayesian plasticity

Sources / inspiration: MATHLIB, SYNAPTIC-SAMPLING.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.SynapticSamplingToy

open Knowledge.Mathematics.DetailedBalance
structure Rates where
  lose : ℝ
  gain : ℝ
def LocalRatesValid (r : Rates) : Prop := r.lose ∈ Set.Icc (0:ℝ) 1 ∧ r.gain ∈ Set.Icc (0:ℝ) 1
def occupancyStep (r : Rates) (p : ℝ) : ℝ := advance r.lose r.gain p
theorem balanced_occupancy (r : Rates) (p : ℝ) (h : Balanced r.lose r.gain p) : occupancyStep r p=p := balanced_fixed _ _ _ h
theorem valid_occupancy (r : Rates) (p : ℝ) (h : LocalRatesValid r) (hp : p ∈ Set.Icc (0:ℝ) 1) : occupancyStep r p ∈ Set.Icc (0:ℝ) 1 := bounds _ _ _ h.1 h.2 hp
theorem symmetric_half_fixed (r : Rates) (h : r.lose=r.gain) : occupancyStep r (1/2)=1/2 := by apply balanced_occupancy; unfold Balanced; rw [h]; ring
def PosteriorMatchingTarget (r : Rates) (desired : ℝ) : Prop := LocalRatesValid r ∧ Balanced r.lose r.gain desired

end Knowledge.Neurobiology.SynapticSamplingToy
