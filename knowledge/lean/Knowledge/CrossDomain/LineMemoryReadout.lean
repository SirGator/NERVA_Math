import Mathlib
import Knowledge.Mathematics.LineAttractor
import Knowledge.Foundations.Locality

/-!
# Preserved line coordinate is not accessible through transverse readout

Sources / inspiration: MATHLIB, LINE-ATTRACTOR, NERVA-FRAME.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.LineMemoryReadout

noncomputable section

open Knowledge.Mathematics.LineAttractor
open Knowledge.Foundations.Locality
theorem line_memory_not_transverse (q : ℝ) (n : ℕ) : ¬ FactorsThrough (fun s : ℝ × ℝ => (run q s n).2) Prod.fst := by
  apply impossible_local_target _ _ (0,0) (1,0)
  · simp [run_formula]
  · norm_num
theorem native_line_readout (q : ℝ) (n : ℕ) : FactorsThrough (fun s : ℝ × ℝ => (run q s n).1) Prod.fst := by
  exact ⟨id,fun s => memory_exact q s n⟩

end

end Knowledge.CrossDomain.LineMemoryReadout
