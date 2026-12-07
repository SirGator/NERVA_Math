import Mathlib
import Knowledge.ArtificialIntelligence.RelevantCompression
import Knowledge.Foundations.Locality

/-!
# Task sufficiency rather than full reconstruction determines local realizability

Sources / inspiration: MATHLIB, BOTTLENECK, NERVA-COUPLING.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.CompressionAndLocalLearning

noncomputable section

open Knowledge.ArtificialIntelligence.RelevantCompression
open Knowledge.Foundations.Locality
theorem sufficiency_equivalence (o : S → O) (d : S → A) : Sufficient o d ↔ FactorsThrough o d := Iff.rfl
theorem joint_local_targets (o : S → O) (a : S → A) (b : S → B) (ha : FactorsThrough o a) (hb : FactorsThrough o b) : FactorsThrough o (fun s => (a s,b s)) := joint_sufficient o a b ha hb
theorem local_target_blocks_joint (o : S → O) (a : S → A) (b : S → B) (h : ¬ FactorsThrough o a) : ¬ FactorsThrough o (fun s => (a s,b s)) := by
  rintro ⟨f,hf⟩; apply h; exact ⟨fun z => (f z).1,by intro s; exact congrArg Prod.fst (hf s)⟩

end

end Knowledge.CrossDomain.CompressionAndLocalLearning
