import Mathlib

/-!
# Hamming-like distance and unique decoding

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Mathematics.FiniteCodeDistance

def disagreement [DecidableEq A] (x y : Fin n → A) : ℕ := (Finset.univ.filter (fun i => x i ≠ y i)).card
def Separates [DecidableEq A] (code : M → Fin n → A) (d : ℕ) : Prop := ∀ x y, x ≠ y → d ≤ disagreement (code x) (code y)
theorem disagreement_self [DecidableEq A] (x : Fin n → A) : disagreement x x = 0 := by simp [disagreement]
theorem disagreement_symm [DecidableEq A] (x y : Fin n → A) : disagreement x y = disagreement y x := by simp [disagreement, ne_comm]
theorem disagreement_le_length [DecidableEq A] (x y : Fin n → A) : disagreement x y ≤ n := by unfold disagreement; simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i ≠ y i)
theorem positive_separation_injective [DecidableEq A] (code : M → Fin n → A) (d : ℕ) (hd : 0 < d) (h : Separates code d) : Function.Injective code := by
  intro x y he; by_contra hn; have hh := h x y hn; rw [he,disagreement_self] at hh; omega
def UniqueDecodingTarget [DecidableEq A] (code : M → Fin n → A) (r : ℕ) : Prop := ∀ z x y, disagreement (code x) z ≤ r → disagreement (code y) z ≤ r → x = y

end Knowledge.Mathematics.FiniteCodeDistance
