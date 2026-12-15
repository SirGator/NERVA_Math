module

public import Research.LinkStudy.Degree

@[expose] public section

/-! LR-0081. Each next-wave responder needs distinct active predecessors
from one preceding wave; no compensating external inputs. -/
namespace Research.LinkStudy.Waves
open Degree Finset

variable {n : ℕ} {p : Parents n} {src dst : Finset (Fin n)} {q b : ℕ}

theorem between (p : Parents n) (src dst : Finset (Fin n)) :
    ∑ v ∈ dst, (src ∩ p v).card = ∑ u ∈ src, (dst ∩ outputs p u).card := by
  have eq (s t : Finset (Fin n)) :
      (s ∩ t).card = ∑ i ∈ s, if i ∈ t then 1 else 0 := by
    rw [← card_filter]
    congr 1
  simp_rw [eq]
  rw [sum_comm]
  simp [outputs]

theorem one_wave (needs : ∀ v ∈ dst, q ≤ (src ∩ p v).card)
    (limits : ∀ u ∈ src, (dst ∩ outputs p u).card ≤ b) :
    dst.card * q ≤ src.card * b := by
  calc
    _ = ∑ _v ∈ dst, q := by simp
    _ ≤ _ := sum_le_sum needs
    _ = _ := between p src dst
    _ ≤ ∑ _u ∈ src, b := sum_le_sum limits
    _ = _ := by simp

theorem chain (w : ℕ → Finset (Fin n)) (h : ℕ)
    (needed : ∀ i < h, ∀ v ∈ w (i+1), q ≤ (w i ∩ p v).card)
    (bounded : ∀ i < h, ∀ u ∈ w i, (w (i+1) ∩ outputs p u).card ≤ b) :
    (w h).card * q^h ≤ (w 0).card * b^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have step := one_wave (needed h (by omega)) (bounded h (by omega))
    have previous := ih (fun i hi => needed i (by omega)) (fun i hi => bounded i (by omega))
    calc
      _ = ((w (h+1)).card * q) * q^h := by ring
      _ ≤ ((w h).card * b) * q^h := Nat.mul_le_mul_right _ step
      _ = ((w h).card * q^h) * b := by ring
      _ ≤ ((w 0).card * b^h) * b := Nat.mul_le_mul_right _ previous
      _ = _ := by ring

/-- If all output counts are limited by b, an active set smaller than
the demand of one new responder after h steps guarantees extinction. -/
theorem extinction (w : ℕ → Finset (Fin n)) (h : ℕ)
    (needed : ∀ i < h, ∀ v ∈ w (i+1), q ≤ (w i ∩ p v).card)
    (bounded : ∀ i < h, ∀ u ∈ w i, (w (i+1) ∩ outputs p u).card ≤ b)
    (insufficient : (w 0).card * b^h < q^h) : w h = ∅ := by
  have lt := lt_of_le_of_lt (chain w h needed bounded) insufficient
  by_contra active
  have positive : 1 ≤ (w h).card := card_pos.mpr (nonempty_iff_ne_empty.mpr active)
  exact lt.not_ge (by simpa using Nat.mul_le_mul_right (q^h) positive)

/-- Same degree sequence, different two-stage access from cell zero. -/
theorem routing :
    ∃ a b : Parents 4, simple a ∧ simple b ∧
      (∀ v, (a v).card = 1 ∧ (b v).card = 1 ∧
        (outputs a v).card = 1 ∧ (outputs b v).card = 1) ∧
      (∃ i ∈ a 2, 0 ∈ a i) ∧ ¬∃ i ∈ b 2, 0 ∈ b i := by
  refine ⟨fun v => {v+3},fun v => {v+2},?_⟩
  simp only [simple,outputs]
  decide

end Research.LinkStudy.Waves
