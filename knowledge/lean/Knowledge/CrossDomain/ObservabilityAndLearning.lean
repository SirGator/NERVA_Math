import Mathlib

/-!
# Separating latent acquisition from native behavioral retrieval

Sources / inspiration: EFFECTOME, NERVA-DEFERRED, NERVA-FRAME.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.CrossDomain.ObservabilityAndLearning

def LatentChange (encode : S → M) (a b : S) : Prop := encode a ≠ encode b
def OutputChange (read : S → U → Y) (a b : S) : Prop := ∃ u, read a u ≠ read b u
def BehavioralEquivalent (read : S → U → Y) (a b : S) : Prop := ∀ u, read a u = read b u
def ReadFactors (encode : S → M) (read : S → U → Y) (decode : M → U → Y) : Prop := ∀ s u, read s u = decode (encode s) u

theorem output_change_requires_latent_change (e : S → M) (r : S → U → Y) (d : M → U → Y) (h : ReadFactors e r d) (a b : S) (ho : OutputChange r a b) : LatentChange e a b := by
  intro he; obtain ⟨u,hn⟩ := ho; apply hn; rw [h a u,h b u,he]
theorem equivalence_excludes_output_change (r : S → U → Y) (a b : S) (h : BehavioralEquivalent r a b) : ¬ OutputChange r a b := by rintro ⟨u,hn⟩; exact hn (h u)
theorem latent_change_no_output_counterexample : ∃ a b : Bool, LatentChange id a b ∧ BehavioralEquivalent (fun (_ : Bool) (_ : Unit) => 0) a b := ⟨false,true,by decide,by intro u; rfl⟩
def RetrievalBottleneckHypothesis (e : S → M) (r : S → U → Y) (a b : S) : Prop := LatentChange e a b ∧ BehavioralEquivalent r a b
def DiagnosticProbeTarget (r : S → U → Y) (a b : S) (allowed : Set U) : Prop := ∃ u ∈ allowed,r a u ≠ r b u

end Knowledge.CrossDomain.ObservabilityAndLearning
