import Mathlib

/-!
# Learning as elimination of inconsistent hypotheses

Sources / inspiration: MATHLIB, ANGLUIN.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.VersionSpace

noncomputable section

def consistent (predict : H → X → Y) (data : List (X × Y)) : Set H := {h | ∀ p ∈ data, predict h p.1=p.2}
theorem append_intersection (p : H → X → Y) (a b : List (X × Y)) : consistent p (a++b)=consistent p a ∩ consistent p b := by
  ext h; simp only [consistent,Set.mem_setOf_eq,Set.mem_inter_iff,List.mem_append]; constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx),fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨ha,hb⟩ x (hx|hx); exact ha x hx; exact hb x hx
theorem extra_data_shrinks (p : H → X → Y) (a b : List (X × Y)) : consistent p (a++b) ⊆ consistent p a := by rw [append_intersection]; exact Set.inter_subset_left
theorem query_eliminates (p : H → X → Y) (x : X) (y : Y) (h : H) (hne : p h x≠y) : h ∉ consistent p [(x,y)] := by
  intro hc; exact hne (hc (x,y) (by simp))
def IdentifiableTarget (p : H → X → Y) (h : H) : Prop := ∃ d : List (X × Y), consistent p d={h}

end

end Knowledge.ArtificialIntelligence.VersionSpace
