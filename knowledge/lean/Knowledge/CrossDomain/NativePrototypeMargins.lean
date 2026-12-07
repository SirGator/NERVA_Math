import Mathlib
import Knowledge.ArtificialIntelligence.PrototypeSeparation

/-!
# An externally defined metric margin can certify a fixed native decision

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.NativePrototypeMargins

noncomputable section

open Knowledge.ArtificialIntelligence.PrototypeSeparation
def NativeConsistent [MetricSpace X] (read : X → Bool) (a b : X) : Prop := ∀ x, Correct a b x → read x=true
theorem native_recall_under_noise [MetricSpace X] (read : X → Bool) (a b x : X) (r : ℝ) (hread : NativeConsistent read a b) (hx : dist x a≤r) (hsep : 2*r<dist a b) : read x=true := by exact hread x (robust_nearest a b x r hx hsep)
def NativeMarginProblem [MetricSpace X] (read : X → Bool) (a b : X) : Prop := NativeConsistent read a b ∧ NativeConsistent (fun x => !read x) b a

end

end Knowledge.CrossDomain.NativePrototypeMargins
