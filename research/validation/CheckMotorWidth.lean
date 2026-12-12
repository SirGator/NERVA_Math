import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! H104. The actual integer midpoint formula and an ideal rational
one-step input from rest. No f32 equivalence or claim about LIF histories. -/
namespace Research.MotorWidth

def Population (n : ℕ) := n = 100000 ∨ n = 100000000
def Width (w : ℕ) := w = 64 ∨ w = 256 ∨ w = 1024 ∨ w = 4096

def step (n w : ℕ) := n / (2*w)
def index (n w : ℕ) (key : Fin 2) (j : Fin w) :=
  let center := (2*j.val+1) * step n w
  center - center % 5 + 1 + key.val

variable {n w : ℕ}

theorem spacing (hn : Population n) (hw : Width w) : 12 ≤ step n w := by
  rcases hn with rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> decide +kernel

theorem in_range (hn : Population n) (hw : Width w) (key : Fin 2) (j : Fin w) :
    index n w key j < n := by
  have d := spacing hn hw
  have top : (2*w) * step n w ≤ n := Nat.mul_div_le n (2*w)
  have last := Nat.mul_le_mul_right (step n w) (show (2*j.val+1)+1 ≤ 2*w by omega)
  rw [Nat.add_mul, one_mul] at last
  simp only [index]
  omega

theorem excitatory (n w : ℕ) (key : Fin 2) (j : Fin w) :
    index n w key j % 5 = key.val + 1 ∧ index n w key j % 5 ≠ 0 := by
  simp only [index]
  omega

theorem ordered (hn : Population n) (hw : Width w) (a b : Fin 2)
    {i j : Fin w} (lt : i < j) : index n w a i < index n w b j := by
  have d := spacing hn hw
  have h := Nat.mul_le_mul_right (step n w) (show (2*i.val+1)+2 ≤ 2*j.val+1 by omega)
  rw [Nat.add_mul] at h
  simp only [index]
  omega

/-- All 2*w inputs are distinct, including across keys. -/
theorem injective (hn : Population n) (hw : Width w) :
    Function.Injective (fun p : Fin 2 × Fin w => index n w p.1 p.2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ (eq : index n w a i = index n w b j)
  have ha := (excitatory n w a i).1
  have hb := (excitatory n w b j).1
  have keys : a = b := by omega
  have slots : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((ordered hn hw a b h).ne eq)
    · exact h
    · exact False.elim ((ordered hn hw b a h).ne eq.symm)
  exact Prod.ext keys slots

def weight (w : ℕ) : ℚ := 75/1000 * 64 / w
def drive (w arrivals : ℕ) : ℚ := arrivals * weight w

theorem total (hw : Width w) : drive w w = 24/5 := by
  rcases hw with rfl | rfl | rfl | rfl <;> norm_num [drive, weight]

/-- At threshold one with zero initial potential and no other drive. -/
theorem criterion (hw : Width w) (a : ℕ) :
    1 ≤ drive w a ↔ (5*w+23)/24 ≤ a := by
  have pos : (0 : ℚ) < w := by
    rcases hw with rfl | rfl | rfl | rfl <;> norm_num
  have scaled : (a : ℚ) * (75/1000 * 64) = ((24*a : ℕ) : ℚ)/5 := by
    push_cast
    ring
  rw [drive, weight, ← mul_div_assoc, le_div_iff₀ pos, one_mul, scaled,
      le_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
  norm_cast
  omega

theorem minimum_counts (a : ℕ) :
    (1 ≤ drive 64 a ↔ 14 ≤ a) ∧ (1 ≤ drive 256 a ↔ 54 ≤ a) ∧
    (1 ≤ drive 1024 a ↔ 214 ≤ a) ∧ (1 ≤ drive 4096 a ↔ 854 ≤ a) := by
  exact ⟨criterion (Or.inl rfl) a, criterion (Or.inr (Or.inl rfl)) a,
    criterion (Or.inr (Or.inr (Or.inl rfl))) a, criterion (Or.inr (Or.inr (Or.inr rfl))) a⟩

/-- Sufficient separation of two midpoint grids. The coarser half-step
is an even multiple of the finer one plus a small rounding remainder. -/
def separated (n u v : ℕ) :=
  2*u * (step n u % (2 * step n v)) + 7 ≤ step n v

private theorem apart {u v : ℕ} (h : separated n u v) (a b : Fin 2)
    (i : Fin u) (j : Fin v) : index n u a i ≠ index n v b j := by
  let d := step n v
  let r := step n u % (2*d)
  let c := step n u / (2*d)
  let p := (2*i.val+1)*c
  have margin : 2*u*r + 7 ≤ d := h
  have err := Nat.mul_le_mul_right r (show 2*i.val+1 ≤ 2*u by omega)
  have decomposition : step n u = r + (2*d)*c := (Nat.mod_add_div _ _).symm
  have center : (2*i.val+1)*step n u = 2*p*d + (2*i.val+1)*r := by
    rw [decomposition]
    unfold p
    ring
  simp only [index]
  rw [show (2*j.val+1)*step n v = (2*j.val+1)*d by rfl]
  by_cases side : j.val < p
  · have hi := Nat.mul_le_mul_right d (show (2*j.val+1)+1 ≤ 2*p by omega)
    rw [Nat.add_mul, one_mul] at hi
    omega
  · have lo := Nat.mul_le_mul_right d (show 2*p+1 ≤ 2*j.val+1 by omega)
    rw [Nat.add_mul, one_mul] at lo
    omega

theorem no_overlap (hn : Population n) (a b : Fin 2) (i : Fin 64) (j : Fin 256) :
    index n 64 a i ≠ index n 256 b j := by
  apply apart _ a b i j
  unfold separated
  rcases hn with rfl | rfl <;> decide +kernel

theorem large_no_overlap {u v : ℕ} (hu : Width u) (hv : Width v) (lt : u < v)
    (a b : Fin 2) (i : Fin u) (j : Fin v) : index 100000000 u a i ≠ index 100000000 v b j := by
  apply apart _ a b i j
  unfold separated
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    first | omega | decide +kernel

open scoped Classical

noncomputable def readout (n w : ℕ) (key : Fin 2) (spikes : ℕ → Prop) : ℚ :=
  drive w (Finset.univ.filter fun j : Fin w => spikes (index n w key j)).card

/-- One fixed pair of core patterns (all 64 sources of a given key
versus silence). The narrow readout distinguishes them. The 256-source
readout loses the difference on BOTH keys despite identical total weight. -/
theorem lost_distinction (hn : Population n) (key : Fin 2) :
    ∃ spikes : ℕ → Prop,
      readout n 64 key spikes = 24/5 ∧ readout n 64 key (fun _ => False) = 0 ∧
      ∀ b, readout n 256 b spikes = readout n 256 b (fun _ => False) := by
  let spikes := fun x => ∃ j, index n 64 key j = x
  have on (j : Fin 64) : spikes (index n 64 key j) := ⟨j, rfl⟩
  have off (b : Fin 2) (j : Fin 256) : ¬spikes (index n 256 b j) := by
    rintro ⟨i,eq⟩
    exact no_overlap hn key b i j eq
  refine ⟨spikes, ?_, ?_, ?_⟩
  · simpa [readout, on] using (total (w := 64) (Or.inl rfl))
  · simp [readout, drive]
  · intro b
    simp [readout, off]

end Research.MotorWidth
