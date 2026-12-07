import Mathlib

/-!
# Sufficient streaming summaries and mergeability

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ComputerScience.IncrementalSummaries

variable {A M Y : Type*}
def Mergeable (summarize : List A → M) (merge : M → M → M) : Prop := ∀ xs ys, summarize (xs++ys) = merge (summarize xs) (summarize ys)
def Sufficient (summarize : List A → M) (target : List A → Y) : Prop := ∃ read : M → Y, ∀ xs, read (summarize xs) = target xs
theorem mergeable_collision_persists (s : List A → M) (merge : M → M → M) (h : Mergeable s merge) {xs ys : List A} (he : s xs=s ys) (zs : List A) : s (xs++zs)=s (ys++zs) := by rw [h,h,he]
theorem sufficient_collision (s : List A → M) (target : List A → Y) (h : Sufficient s target) {xs ys : List A} (he : s xs=s ys) : target xs=target ys := by obtain ⟨r,hr⟩ := h; rw [← hr xs,← hr ys,he]
theorem merge_associative_on_images (s : List A → M) (m : M → M → M) (h : Mergeable s m) (xs ys zs : List A) : m (m (s xs) (s ys)) (s zs) = m (s xs) (m (s ys) (s zs)) := by rw [← h xs ys,← h,← h ys zs,← h,List.append_assoc]
def BoundedExactStreamingTarget [Fintype M] (s : List A → M) (target : List A → Y) (budget : ℕ) : Prop := Sufficient s target ∧ Fintype.card M ≤ budget

end Knowledge.ComputerScience.IncrementalSummaries
