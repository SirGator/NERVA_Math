import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-! H103. Structural comparison of the four recurrent source slots in
H100 and the affine ring. ZMod N models modular indexing. The statements
do not concern firing probabilities, weights, mixing time or learning. -/
namespace Research.AffineRing

def studied (n : ℕ) : Prop :=
  n = 100000 ∨ n = 1000000 ∨ n = 5000000 ∨ n = 10000000 ∨
  n = 25000000 ∨ n = 50000000 ∨ n = 100000000

variable {N : ℕ}

theorem arithmetic (h : studied N) :
    Nat.gcd 11 N = 1 ∧ 5 ∣ N ∧ (N / 8 + 17) % 5 = 2 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def forward (i : ZMod N) := 11 * i + 2
def backward (i : ZMod N) := 11⁻¹ * (i - 2)

theorem inv11 (h : studied N) : (11 : ZMod N) * 11⁻¹ = 1 := by
  simpa using ZMod.coe_mul_inv_eq_one 11 (show Nat.Coprime 11 N from (arithmetic h).1)

theorem inverse (h : studied N) (i : ZMod N) :
    forward (backward i) = i ∧ backward (forward i) = i := by
  unfold forward backward
  constructor
  · rw [← mul_assoc, inv11 h, one_mul, sub_add_cancel]
  · rw [add_sub_cancel_right, ← mul_assoc, mul_comm _ (11 : ZMod N), inv11 h, one_mul]

-- Slot order is part of the comparison. The negative long step is
-- replaced by the inverse permutation and the positive step by its forward map.
def source (i : ZMod N) : Fin 4 → ZMod N
  | 0 => i - 1
  | 1 => i + 1
  | 2 => backward i
  | 3 => forward i

def original (i : ZMod N) : Fin 4 → ZMod N
  | 0 => i - 1
  | 1 => i + 1
  | 2 => i - ↑(N / 8 + 17)
  | 3 => i + ↑(N / 8 + 17)

def delta : Fin 4 → ZMod 5
  | 0 => -1
  | 1 => 1
  | 2 => -2
  | 3 => 2

def reduce (h : studied N) := ZMod.castHom (arithmetic h).2.1 (ZMod 5)

/-- The four source indices carry the same residues as their old
counterparts. The inverse direction follows from the forward identity. -/
theorem residues (h : studied N) (i : ZMod N) (k : Fin 4) :
    reduce h (source i k) = reduce h i + delta k ∧
    reduce h (original i k) = reduce h i + delta k := by
  have plus (j : ZMod N) : reduce h (forward j) = reduce h j + 2 := by
    rw [forward, map_add, map_mul, map_ofNat, map_ofNat, show (11 : ZMod 5) = 1 by decide, one_mul]
  have minus : reduce h (backward i) = reduce h i - 2 := by
    apply eq_sub_of_add_eq
    rw [← plus, (inverse h i).1]
  have long : reduce h (↑(N / 8 + 17) : ZMod N) = 2 := by
    rw [map_natCast, ← ZMod.natCast_mod _ 5, (arithmetic h).2.2]
    rfl
  fin_cases k
  · simp [source, original, delta, sub_eq_add_neg]
  · simp [source, original, delta]
  · change reduce h (backward i) = _ + -2 ∧ reduce h (i - ↑(N/8 + 17)) = _ + -2
    rw [minus, map_sub, long, sub_eq_add_neg]
    exact ⟨rfl, rfl⟩
  · change reduce h (forward i) = _ + 2 ∧ reduce h (i + ↑(N/8 + 17)) = _ + 2
    rw [plus, map_add, long]
    exact ⟨rfl, rfl⟩

variable [NeZero N]

theorem reduced_value (h : studied N) (i : ZMod N) : (reduce h i).val = i.val % 5 := by
  change (ZMod.cast i : ZMod 5).val = _
  rw [← ZMod.natCast_val, ZMod.val_natCast]

theorem preserves_inhibition (h : studied N) (i : ZMod N) (k : Fin 4) :
    (source i k).val % 5 = 0 ↔ (original i k).val % 5 = 0 := by
  rw [← reduced_value h, ← reduced_value h (original i k), (residues h i k).1, (residues h i k).2]

/-- A target in inhibitory class 0 has no inhibitory recurrent source.
Every other target has exactly one. This degree pattern survives rewiring. -/
theorem inhibitory_slots (h : studied N) (i : ZMod N) :
    (Finset.univ.filter fun k => (source i k).val % 5 = 0).card =
      if i.val % 5 = 0 then 0 else 1 := by
  have five : ∀ a : ZMod 5, (Finset.univ.filter fun k => (a + delta k).val = 0).card =
      if a.val = 0 then 0 else 1 := by decide +kernel
  simp only [← reduced_value h, (residues h i _).1]
  exact five (reduce h i)

omit [NeZero N] in
theorem distinct (h : studied N) (i : ZMod N) :
    Function.Injective (source i) ∧ ∀ k, source i k ≠ i := by
  have codes : (∀ k j, delta k = delta j → k = j) ∧ (∀ k, delta k ≠ 0) := by decide +kernel
  constructor
  · intro k j eq
    have same := congrArg (reduce h) eq
    rw [(residues h i k).1, (residues h i j).1] at same
    exact codes.1 k j (add_left_cancel same)
  · intro k eq
    have same := congrArg (reduce h) eq
    rw [(residues h i k).1] at same
    exact codes.2 k (add_left_cancel (same.trans (add_zero _).symm))

def incoming (i : ZMod N) := Finset.univ.image (source i)
def outgoing (i : ZMod N) := Finset.univ.filter fun j => i ∈ incoming j

def reverseSlot : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

omit [NeZero N] in
theorem reciprocal (h : studied N) {i j : ZMod N} (mem : j ∈ incoming i) :
    i ∈ incoming j := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp mem
  refine Finset.mem_image.mpr ⟨reverseSlot k, Finset.mem_univ _, ?_⟩
  fin_cases k <;> simp [reverseSlot, source, (inverse h i).1, (inverse h i).2]

theorem regular (h : studied N) (i : ZMod N) :
    (incoming i).card = 4 ∧ (outgoing i).card = 4 ∧ i ∉ incoming i := by
  have sets : outgoing i = incoming i := by
    ext j
    simp only [outgoing, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨reciprocal h, reciprocal h⟩
  rw [sets]
  have count : (incoming i).card = 4 := by
    rw [incoming, Finset.card_image_of_injective _ (distinct h i).1]
    simp
  refine ⟨count, count, ?_⟩
  intro hi
  obtain ⟨k, _, eq⟩ := Finset.mem_image.mp hi
  exact (distinct h i).2 k eq

/-- A directed path counts hops from a source to a target. -/
inductive Route (i : ZMod N) : ZMod N → ℕ → Prop
  | start : Route i i 0
  | hop {j k : ZMod N} {n : ℕ} (prev : Route i j n) (edge : j ∈ incoming k) :
      Route i k (n+1)

theorem connected (i j : ZMod N) : ∃ n < N, Route i j n := by
  have walk (n : ℕ) : Route i (i + n) n := by
    induction n with
    | zero => simpa using Route.start (i := i)
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact .hop ih (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, add_sub_cancel_right _ _⟩)
  refine ⟨(j-i).val, ZMod.val_lt _, ?_⟩
  simpa [ZMod.natCast_zmod_val] using walk (j-i).val

end Research.AffineRing
