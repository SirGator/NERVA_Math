import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-! H106. Static geometry of the 29-port interface at seven core sizes.
Neither the occurrence of spikes nor an influence on learning is assumed. -/
namespace Research.TerminalScale

abbrev Port := Fin 29
abbrev Contact := Fin 256
abbrev Region := Fin 8
abbrev CopySlot := Fin 16

def Studied (n : ℕ) :=
  n = 100000 ∨ n = 1000000 ∨ n = 5000000 ∨ n = 10000000 ∨
  n = 25000000 ∨ n = 50000000 ∨ n = 100000000

def midpoint (n : ℕ) (j : Contact) := (2*j.val+1) * (n/(2*256))

def center (n : ℕ) (j : Contact) :=
  if n = 100000 then (j.val/32)*12500 + 640 + 375*(j.val%32) else midpoint n j

def assign (base : ℕ) (k : Port) := base - base%5 + 1 + k.val + k.val/4
def source (n : ℕ) (k : Port) (j : Contact) := assign (center n j) k

def offset (k : Port) (i : CopySlot) :=
  if k.val < 2 then 2*i.val + k.val else 16*k.val + i.val

def receiver (n : ℕ) (k : Port) (r : Region) (i : CopySlot) := r.val*(n/8) + offset k i

variable {n : ℕ}

/-- The small-size exception matters. With the unmodified midpoint
the first source for port 0 would itself receive a copy of port 12. -/
theorem old_collision :
    assign (midpoint 100000 0) 0 = 196 ∧ receiver 100000 12 0 4 = 196 ∧
    source 100000 0 0 = 641 := by decide +kernel

theorem excitatory (n : ℕ) (k : Port) (j : Contact) :
    source n k j % 5 = k.val % 4 + 1 ∧ source n k j % 5 ≠ 0 := by
  unfold source assign
  omega

theorem spaced (hn : Studied n) (i j : Contact) (lt : i < j) :
    center n i + 375 ≤ center n j := by
  change i.val < j.val at lt
  have : i.val/32 ≤ j.val/32 := Nat.div_le_div_right (Nat.le_of_lt lt)
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [center, midpoint] <;> omega

theorem sources_distinct (hn : Studied n) :
    Function.Injective (fun p : Port × Contact => source n p.1 p.2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ (eq : source n a i = source n b j)
  unfold source assign at eq
  have same : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := spaced hn i j h
      omega
    · exact h
    · have := spaced hn j i h
      omega
  subst j
  have ports : a = b := by apply Fin.ext; omega
  exact Prod.ext ports rfl

/-- Uniform margins in the intended region after rounding and port shifts. -/
theorem bounds (hn : Studied n) (k : Port) (j : Contact) :
    j.val/32*(n/8) + 641 ≤ source n k j ∧
    source n k j + 199 ≤ (j.val/32+1)*(n/8) := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [source, assign, center, midpoint] <;> omega

theorem width (hn : Studied n) : 12500 ≤ n/8 ∧ 8*(n/8) = n := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem position (hn : Studied n) (x r : ℕ) (hr : r < 8)
    (lo : r*(n/8) ≤ x) (hi : x < (r+1)*(n/8)) :
    x < n ∧ x / (n/8) = r := by
  have lim := Nat.mul_le_mul_right (n/8) (show r+1 ≤ 8 by omega)
  rw [(width hn).2] at lim
  have pos : 0 < n/8 := lt_of_lt_of_le (by decide : 0 < 12500) (width hn).1
  exact ⟨lt_of_lt_of_le hi lim, le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).2 hi)) ((Nat.le_div_iff_mul_le pos).2 lo)⟩

theorem location (hn : Studied n) (k : Port) (j : Contact) :
    source n k j < n ∧ source n k j / (n/8) = j.val/32 := by
  have := bounds hn k j
  exact position hn _ _ (by omega) (by omega) (by omega)

theorem receiver_location (hn : Studied n) (k : Port) (r : Region) (i : CopySlot) :
    receiver n k r i < n ∧ receiver n k r i / (n/8) = r.val := by
  have := (width hn).1
  apply position hn _ _ r.isLt
  · exact Nat.le_add_right _ _
  · rw [Nat.add_mul, one_mul]
    unfold receiver offset
    split <;> omega

theorem separate (hn : Studied n) (k b : Port) (j : Contact) (r : Region) (i : CopySlot) :
    source n k j ≠ receiver n b r i := by
  intro eq
  have same : j.val/32 = r.val := by
    rw [← (location hn k j).2, ← (receiver_location hn b r i).2, eq]
  have low := (bounds hn k j).1
  rw [same, eq] at low
  unfold receiver offset at low
  split at low <;> omega

theorem receivers_distinct (hn : Studied n) :
    Function.Injective (fun p : Port × Region × CopySlot => receiver n p.1 p.2.1 p.2.2) := by
  rintro ⟨a,r,i⟩ ⟨b,s,j⟩ (eq : receiver n a r i = receiver n b s j)
  have region : r = s := by
    apply Fin.ext
    rw [← (receiver_location hn a r i).2, ← (receiver_location hn b s j).2, eq]
  subst s
  have slots : offset a i = offset b j := Nat.add_left_cancel eq
  unfold offset at slots
  suffices a.val = b.val ∧ i.val = j.val from
    Prod.ext (Fin.ext this.1) (Prod.ext rfl (Fin.ext this.2))
  split at slots <;> split at slots <;> omega

theorem counts (hn : Studied n) :
    (Finset.univ.image fun p : Port × Contact => source n p.1 p.2).card = 7424 ∧
    (Finset.univ.image fun p : Port × Region × CopySlot =>
      receiver n p.1 p.2.1 p.2.2).card = 3712 := by
  rw [Finset.card_image_of_injective _ (sources_distinct hn),
      Finset.card_image_of_injective _ (receivers_distinct hn)]
  simp [Port, Region, CopySlot, Contact, Fintype.card_prod]

def slot (r : Region) (i : Fin 32) : Contact := ⟨32*r.val+i.val, by omega⟩

theorem per_region (hn : Studied n) (k : Port) (r : Region) :
    ((Finset.univ.filter fun j => source n k j / (n/8) = r.val).image (source n k)).card = 32 := by
  have src : Function.Injective (source n k) := by
    intro i j h
    exact congrArg Prod.snd (sources_distinct hn (a₁ := (k,i)) (a₂ := (k,j)) h)
  have inj : Function.Injective (slot r) := by
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have block : (Finset.univ.filter fun j => source n k j / (n/8) = r.val) =
      Finset.univ.image (slot r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, (location hn k j).2]
    constructor
    · intro h
      exact ⟨⟨j.val%32, by omega⟩, Fin.ext (by simp only [slot]; omega)⟩
    · rintro ⟨i,rfl⟩
      simp only [slot]
      omega
  rw [Finset.card_image_of_injective _ src, block, Finset.card_image_of_injective _ inj]
  simp

end Research.TerminalScale
