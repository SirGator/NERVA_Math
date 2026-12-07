import Mathlib

/-!
# Report channel cardinality versus distinguishable internal contents

Sources / inspiration: MATHLIB, GNWT, AI-CONSCIOUSNESS.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Consciousness.ReportChannelCapacity

noncomputable section

def CompleteReport (encode : S → R) (decode : R → S) : Prop := ∀ s, decode (encode s)=s
theorem complete_implies_injective (e : S → R) (d : R → S) (h : CompleteReport e d) : Function.Injective e := by
  intro a b hab; calc
    a = d (e a) := (h a).symm
    _ = d (e b) := congrArg d hab
    _ = b := h b
theorem finite_report_bound [Fintype S] [Fintype R] (e : S → R) (d : R → S) (h : CompleteReport e d) : Fintype.card S≤Fintype.card R := Fintype.card_le_of_injective e (complete_implies_injective e d h)

end

end Knowledge.Consciousness.ReportChannelCapacity
