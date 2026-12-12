import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! Structural checks for the seven implicit recurrent cores. A path is
only a possible route, irrespective of signs, thresholds, or firing.
One visual contact per core cell is separate from recurrent transport.
Two A/D output cells are outside this indexing and the recurrent counts. -/
namespace Research.HundredMillion

abbrev Cell := Fin 100000000
abbrev Region := Fin 8

def studied (n : ℕ) : Prop :=
  n = 100000 ∨ n = 1000000 ∨ n = 5000000 ∨ n = 10000000 ∨
  n = 25000000 ∨ n = 50000000 ∨ n = 100000000

variable {N : ℕ}

theorem dimensions (h : studied N) : 8 * (N / 8) = N ∧ 12500 ≤ N / 8 := by
  unfold studied at h
  omega

/-- Each region is one contiguous interval. The inverse sends (r,k)
to k + (N/8)*r. Regions may still read each other's old states. -/
def layout (h : studied N) : Fin N ≃ Region × Fin (N / 8) :=
  ((finProdFinEquiv : Region × Fin (N / 8) ≃ Fin (8 * (N / 8))).trans
    (finCongr (dimensions h).1)).symm

theorem contiguous (h : studied N) (r : Region) (k : Fin (N / 8)) :
    ((layout h).symm (r, k)).val = k.val + (N / 8) * r.val := rfl

def partition : Cell ≃ Region × Fin 12500000 := layout (by unfold studied; omega)

def shift (i : Fin N) (d : ℤ) : Fin N :=
  ⟨(((i.val : ℤ) + d) % N).toNat, by
    have hi := i.isLt
    have := Int.emod_lt_of_pos ((i.val : ℤ) + d) (show (0 : ℤ) < N by omega)
    omega⟩

theorem shift_add (i : Fin N) (a b : ℤ) : shift (shift i a) b = shift i (a+b) := by
  ext
  have hi := i.isLt
  have pos : (N : ℤ) ≠ 0 := by omega
  simp only [shift, Int.toNat_of_nonneg (Int.emod_nonneg _ pos),
    Int.emod_add_emod, add_assoc]

theorem shift_zero (i : Fin N) : shift i 0 = i := by
  ext
  have hi : (i.val : ℤ) % N = i.val := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [shift, add_zero, hi, Int.toNat_natCast]

private theorem no_alias (i : Fin N) {a b : ℤ} (eq : shift i a = shift i b)
    (lo : b - a < N) (hi : a - b < N) : a = b := by
  have smaller {x y : ℤ} (same : shift i x = shift i y)
      (lt : y < x) (near : x - y < N) : False := by
    have f := congrArg (fun j => (shift j (-y - i.val)).val) same
    simp only [shift_add] at f
    simp only [shift, show (i.val : ℤ) + (x + (-y - i.val)) = x - y by omega,
      show (i.val : ℤ) + (y + (-y - i.val)) = 0 by omega, Int.zero_emod,
      Int.emod_eq_of_lt (by omega : 0 ≤ x - y) near] at f
    omega
  rcases lt_trichotomy a b with lt | eq' | gt
  · exact (smaller eq.symm lt lo).elim
  · exact eq'
  · exact (smaller eq gt hi).elim

def jump (n : ℕ) : ℤ := (↑(n / 8) : ℤ) + 17
def offsets (n : ℕ) : Finset ℤ := {1, -1, jump n, -jump n}
def neighbors (i : Fin N) := (offsets N).image (shift i)

/-- The offset set is symmetric. Each target has exactly four different
recurrent sources and no self contact. -/
theorem degree (h : studied N) (i : Fin N) : (neighbors i).card = 4 ∧ i ∉ neighbors i := by
  have large := dimensions h
  have sep : 1 < jump N ∧ 2 * jump N < N := by unfold jump; omega
  constructor
  · unfold neighbors
    rw [Finset.card_image_of_injOn]
    · unfold offsets
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
    · intro a ha b hb eq
      simp [offsets] at ha hb
      exact no_alias i eq (by omega) (by omega)
  · intro mem
    obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp mem
    simp [offsets] at ha
    have := no_alias i (eq.trans (shift_zero i).symm) (by omega) (by omega)
    omega

theorem symmetric {i j : Fin N} (hj : j ∈ neighbors i) : i ∈ neighbors j := by
  obtain ⟨d, allowed, rfl⟩ := Finset.mem_image.mp hj
  refine Finset.mem_image.mpr ⟨-d, ?_, ?_⟩
  · simp [offsets] at allowed ⊢
    omega
  · rw [shift_add, add_neg_cancel, shift_zero]

theorem contacts (h : studied N) : (∑ i : Fin N, (neighbors i).card) = N * 4 := by
  simp [fun i => (degree h i).1]

theorem recurrent_contacts : (∑ i : Cell, (neighbors i).card) = 400000000 :=
  contacts (by unfold studied; omega)

inductive Route (i : Fin N) : Fin N → ℕ → Prop
  | start : Route i i 0
  | hop {j : Fin N} {n : ℕ} (prev : Route i j n) (d : ℤ) (allowed : d ∈ offsets N) :
      Route i (shift j d) (n+1)

theorem connected (i j : Fin N) : ∃ n < N, Route i j n := by
  have forward (n : ℕ) : Route i (shift i n) n := by
    induction n with
    | zero => rw [Nat.cast_zero, shift_zero]; exact .start
    | succ n ih =>
      have next := Route.hop ih 1 (by simp [offsets])
      rw [shift_add] at next
      simpa using next
  have hj : (j.val : ℤ) % N = j.val := Int.emod_eq_of_lt (by omega) (by omega)
  let n := if i.val ≤ j.val then j.val - i.val else j.val + N - i.val
  have reach : shift i n = j := by
    ext
    simp only [shift]
    unfold n
    split
    · rw [show (i.val : ℤ) + ↑(j.val - i.val) = j.val by omega, hj, Int.toNat_natCast]
    · rw [show (i.val : ℤ) + ↑(j.val + N - i.val) = j.val + (N : ℤ) by omega,
        Int.add_emod_right, hj, Int.toNat_natCast]
  exact ⟨n, by unfold n; split <;> omega, reach ▸ forward n⟩

/-- All paths with at most four hops lie in a two-dimensional diamond
projected onto the ring. Many different orders have the same effect. -/
theorem displacement {i j : Fin N} {n : ℕ} (path : Route i j n) :
    ∃ a b : ℤ, a.natAbs + b.natAbs ≤ n ∧ shift i (a + jump N * b) = j := by
  induction path with
  | start =>
    refine ⟨0, 0, by decide, ?_⟩
    simp [shift_zero]
  | @hop j n _ d allowed ih =>
    obtain ⟨a, b, bound, rfl⟩ := ih
    rw [shift_add]
    simp [offsets] at allowed
    rcases allowed with rfl | rfl | rfl | rfl
    · exact ⟨a+1, b, by omega, congrArg (shift i) (by ring)⟩
    · exact ⟨a-1, b, by omega, congrArg (shift i) (by ring)⟩
    · exact ⟨a, b+1, by omega, congrArg (shift i) (by ring)⟩
    · exact ⟨a, b-1, by omega, congrArg (shift i) (by ring)⟩

def diamond : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-4 : ℤ) 4) ×ˢ (Finset.Icc (-4 : ℤ) 4)).filter
    (fun p => p.1.natAbs + p.2.natAbs ≤ 4)

theorem diamond_size : diamond.card = 41 := by decide +kernel

def cone (i : Fin N) := diamond.image (fun p => shift i (p.1 + jump N * p.2))

/-- Initial source cells are included. No further injections. Distinct
visual channels, sensory neurons and initial core sources need not agree. -/
theorem coverage (sources : Finset (Fin N))
    (cover : ∀ j : Fin N, ∃ i ∈ sources, ∃ n ≤ 4, Route i j n) :
    N ≤ sources.card * 41 := by
  have allCells : Finset.univ ⊆ sources.biUnion cone := by
    intro j _
    obtain ⟨i, hi, n, hn, path⟩ := cover j
    obtain ⟨a, b, bound, eq⟩ := displacement path
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨(a,b), ?_, eq⟩⟩
    simp only [diamond, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have upper := Finset.card_biUnion_le_card_mul sources cone 41
    (fun _ _ => Finset.card_image_le.trans diamond_size.le)
  have size := (Finset.card_le_card allCells).trans upper
  rw [Finset.card_univ, Fintype.card_fin] at size
  exact size

theorem four_hop_requirement (sources : Finset Cell)
    (cover : ∀ j : Cell, ∃ i ∈ sources, ∃ n ≤ 4, Route i j n) :
    2439025 ≤ sources.card := by
  have := coverage sources cover
  omega

end Research.HundredMillion
