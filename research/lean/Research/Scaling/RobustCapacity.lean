module

public import Mathlib
public import Research.Scaling.DiscreteCapacity

@[expose] public section

/-! LR-0074 · NSCRD. Binary bit flips. No assertion about timing jitter or analog noise. -/
namespace Research.Scaling.RobustCapacity

open DiscreteCapacity
abbrev Word (n : ℕ) := Fin n → Bool
variable {n m t : ℕ}

def flip (x : Word n) (s : Finset (Fin n)) : Word n :=
  fun i => if i ∈ s then !(x i) else x i

theorem flip_set (x : Word n) (s : Finset (Fin n)) :
    Finset.univ.filter (fun i => x i ≠ flip x s i) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [flip,h]

def separated (f : Fin m → Word n) (radius : ℕ) : Prop :=
  ∀ i j, i ≠ j → 2*radius < hammingDist (f i) (f j)

theorem corrects {f : Fin m → Word n} (sep : separated f t)
    {i j : Fin m} {y : Word n} (a : hammingDist (f i) y ≤ t)
    (b : hammingDist (f j) y ≤ t) : i = j := by
  by_contra ne
  have triangle := hammingDist_triangle (f i) y (f j)
  rw [hammingDist_comm y] at triangle
  have := sep i j ne
  omega

theorem packing {f : Fin m → Word n} (sep : separated f t) :
    m * (∑ j ∈ Finset.range (t+1), n.choose j) ≤ 2^n := by
  let send (p : Fin m × ↥(sparse n t)) := flip (f p.1) p.2
  have injective : Function.Injective send := by
    rintro ⟨i,s⟩ ⟨j,r⟩ h
    change flip (f i) s = flip (f j) r at h
    have ij : i = j := by
      apply corrects sep (y := flip (f i) s)
      · rw [hammingDist, flip_set]
        exact (mem_sparse _).mp s.property
      · rw [h, hammingDist, flip_set]
        exact (mem_sparse _).mp r.property
    subst j
    have eq : s.val = r.val := by rw [← flip_set (f i) s.val, h, flip_set]
    rw [Subtype.ext eq]
  simpa [Word, sparse_count] using Fintype.card_le_of_injective send injective

theorem additive_unique {x y z ε : ℝ} (far : 2*ε < |x-y|)
    (hx : |x-z| ≤ ε) (hy : |y-z| ≤ ε) : False := by
  linarith [abs_sub_le x z y, abs_sub_comm z y]

end Research.Scaling.RobustCapacity
