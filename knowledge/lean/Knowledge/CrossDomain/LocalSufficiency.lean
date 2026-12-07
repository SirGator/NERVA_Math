import Mathlib

/-!
# Local information enrichment and minimal impossibility bridges

Sources / inspiration: MATHLIB, NERVA-COUPLING, INFOMORPHIC.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.CrossDomain.LocalSufficiency

def Realizable (o : S → L) (target : S → Y) : Prop := ∃ f : L → Y, ∀ s, f (o s)=target s
def enrich (a : S → L) (b : S → M) (s : S) : L × M := (a s,b s)
def FiberConflict (o : S → L) (target : S → Y) : Prop := ∃ x y, o x=o y ∧ target x≠target y
theorem conflict_impossible (o : S → L) (t : S → Y) (h : FiberConflict o t) : ¬ Realizable o t := by rintro ⟨f,hf⟩; obtain ⟨x,y,he,hn⟩:=h; exact hn (by rw [← hf x,← hf y,he])
theorem enrichment_preserves (a : S → L) (b : S → M) (t : S → Y) (h : Realizable a t) : Realizable (enrich a b) t := by obtain ⟨f,hf⟩:=h; exact ⟨fun p=>f p.1,hf⟩
theorem redundant_enrichment (a : S → L) (g : L → M) (t : S → Y) (h : Realizable (enrich a (g ∘ a)) t) : Realizable a t := by obtain ⟨f,hf⟩:=h; exact ⟨fun x=>f (x,g x),hf⟩
theorem enrichment_must_distinguish (a : S → L) (b : S → M) (t : S → Y) (h : Realizable (enrich a b) t) (x y : S) (ha : a x=a y) (hn : t x≠t y) : b x≠b y := by intro hb; exact conflict_impossible (enrich a b) t ⟨x,y,by simp [enrich,ha,hb],hn⟩ h
def MinimalLocalEnrichmentTarget (a : S → L) (b : S → M) (t : S → Y) : Prop := ¬ Realizable a t ∧ Realizable (enrich a b) t

end Knowledge.CrossDomain.LocalSufficiency
