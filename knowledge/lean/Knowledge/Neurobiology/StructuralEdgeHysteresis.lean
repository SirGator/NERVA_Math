import Mathlib

/-!
# Separate formation and removal thresholds for a synapse

Sources / inspiration: MATHLIB, NERVA-DEFERRED.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.StructuralEdgeHysteresis

noncomputable section

def update (lo hi score : ℝ) (present : Bool) : Bool := if score<lo then false else if hi ≤ score then true else present
theorem stable_band (lo hi s : ℝ) (p : Bool) (hl : lo ≤ s) (hh : s<hi) : update lo hi s p=p := by simp [update,not_lt.mpr hl,not_le.mpr hh]
theorem pruning (lo hi s : ℝ) (p : Bool) (h : s<lo) : update lo hi s p=false := by simp [update,h]
theorem formation (lo hi s : ℝ) (p : Bool) (h : hi ≤ s) (hlo : lo≤hi) : update lo hi s p=true := by simp [update,not_lt.mpr (hlo.trans h),h]
theorem band_retains_history (lo hi s : ℝ) (hl : lo ≤ s) (hh : s<hi) : update lo hi s true ≠ update lo hi s false := by rw [stable_band lo hi s true hl hh,stable_band lo hi s false hl hh]; decide

end

end Knowledge.Neurobiology.StructuralEdgeHysteresis
