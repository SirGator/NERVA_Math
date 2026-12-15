import Research.LinkStudy

open Research.LinkStudy Finset
open Degree Counts Overlap Timing

-- LR-0081. A direct sample cannot include its own target.
example : ¬∃ p : Parents 128, simple p ∧ balanced p (128*128) := by
  rw [balanced_iff _ (by decide)]
  decide

example : ∃ p : Parents 128, simple p ∧ balanced p (128*127) :=
  (balanced_iff _ (by decide)).mpr (by decide)

example : ∃ p : Parents 1, simple p ∧ balanced p 0 :=
  (balanced_iff _ (by decide)).mpr (by decide)

example : (256*255/4 : ℕ) = 16320 ∧ 16320/256 = 63 ∧ 16320%256 = 192 := by decide
example : (8192/320 : ℕ) = 25 ∧ 8192%320 = 192 := by decide
example : (8192/384 : ℕ) = 21 ∧ 8192%384 = 128 := by decide
example (p : Parents 320) (h : balanced p 8192) :
    (univ.filter fun v => (p v).card = 26).card = 192 := upper_count h

example : Density.expected 256 16 64 = 1024/255 := by norm_num [Density.expected]
example : Density.expected 256 16 (255/4) = 4 := by norm_num [Density.expected]
example : ratio 127 8 128 2 = none := by decide
example : ratio 0 0 0 0 = some (1,1) ∧ ratio 0 0 0 1 = some (0,1) := by decide
example : ratio 5 2 3 2 = some (3,10) := by decide

-- LR-0082. Denominator C(16,12) = 1820. Retaining four private sites.
example : ratio 16 8 12 4 = some (1820,1820) := by decide
example : ratio 16 7 12 4 = some (1785,1820) := by decide
example : ratio 16 4 12 4 = some (495,1820) := by decide
example : ratio 16 3 12 4 = some (0,1820) := by decide
example : guarantee (range 16) (range 8) 4 4 := by rw [guarantee_iff]; decide
example : ¬guarantee (range 16) (range 9) 4 4 := by rw [guarantee_iff]; decide
example : guarantee ∅ ∅ 4 0 := by rw [guarantee_iff]; decide
example : ∀ lost ⊆ range 16, lost.card ≤ 4 →
    4 ≤ score (range 16 \ lost) (range 16) ∧
    score (range 16 \ lost) (range 11) < score (range 16 \ lost) (range 16) := by
  rw [ideal_gate]
  decide

-- LR-0083. A one-microsecond change can introduce a common endpoint.
example : ¬∃ t, inside 3000 598 t ∧ inside 4500 897 t :=
  (separated_iff (by decide) (by decide) (by decide)).mpr (by decide)
example : inside 3000 600 3600 ∧ inside 4500 900 3600 := by decide
example : drift 0 (fun _ => 300) 3 = 900 := by decide
example : ¬ (∀ start δ, |start| ≤ (0:ℤ) → (∀ i < 3, |δ i| ≤ (300:ℤ)) →
      |drift start δ 3| ≤ 899) := by
  rw [covers_iff _ (by decide) (by decide)]
  decide
example (p : Fin 4 ≃ Fin 4) (x : Fin 4) :
    p x = p x ∧ p (p x) = p (p x) ∧ p (p (p x)) = p (p (p x)) :=
  (Composition.three_links p p p p p p x).mpr ⟨rfl,rfl,rfl⟩
