import Mathlib

/-!
# Distinguishing anatomical reachability from actual functional influence

Sources / inspiration: MATHLIB, EFFECTOME, CONNECTOME, NERVA-DEFERRED.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.CrossDomain.StructuralEffectiveMismatch

def Influences (read : S → Y) (intervene : I → S → S) (s : S) (i : I) : Prop := read (intervene i s)≠read s
def StructuralSufficiency (edge : I → Prop) (read : S → Y) (intervene : I → S → S) (s : S) : Prop := ∀ i, edge i → Influences read intervene s i
def StructuralNecessity (edge : I → Prop) (read : S → Y) (intervene : I → S → S) (s : S) : Prop := ∀ i, Influences read intervene s i → edge i
theorem identity_no_influence (r : S → Y) (s : S) (i : I) : ¬ Influences r (fun _ x=>x) s i := by simp [Influences]
theorem constant_readout_no_influence (y : Y) (f : I → S → S) (s : S) (i : I) : ¬ Influences (fun _=>y) f s i := by simp [Influences]
theorem existing_edge_not_sufficient (edge : I → Prop) (r : S → Y) (f : I → S → S) (s : S) (i : I) (he : edge i) (hn : ¬ Influences r f s i) : ¬ StructuralSufficiency edge r f s := by intro h; exact hn (h i he)
def EffectiveGraphIdentificationTarget (edge : I → Prop) (r : S → Y) (f : I → S → S) (s : S) : Prop := StructuralSufficiency edge r f s ∧ StructuralNecessity edge r f s

end Knowledge.CrossDomain.StructuralEffectiveMismatch
