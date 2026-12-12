import Std

/-! H100 nearest-neighbour STDP clocks, examples/hundred/plastic.rs.
The input here is the word *after* possible resets to zero. The low
four fields are presynaptic ages, the fifth is the postsynaptic age.
Ages 0..10 are allowed. The upper seven bits must be clear. -/
namespace Research.PackedClocks

abbrev Word := BitVec 32

def ONE : Word :=
  1 ||| (1 <<< 5) ||| (1 <<< 10) ||| (1 <<< 15) ||| (1 <<< 20)

def advance (ages : Word) : Word :=
  ages + ONE - (((ages + 6 * ONE) >>> 4) &&& ONE)

def field (ages : Word) (i : Nat) := ((ages >>> (5*i)) &&& 31).toNat

private def parallel (x m : Nat) := x + m - (((x + 6*m) / 16) &&& m)

/-- The mask cannot subtract more than ONE. Both additions are below
2^32, so the machine word and the natural-number computation agree. -/
private theorem natural (x : Word) (bound : x.toNat < 2^25) :
    (advance x).toNat = parallel x.toNat 1082401 := by
  have add : (x + ONE).toNat = x.toNat + 1082401 := by
    rw [BitVec.toNat_add, show ONE.toNat = 1082401 by rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have bias : (x + 6 * ONE).toNat = x.toNat + 6*1082401 := by
    rw [BitVec.toNat_add, show (6 * ONE).toNat = 6*1082401 by rfl]
    exact Nat.mod_eq_of_lt (by omega)
  unfold advance parallel
  rw [BitVec.toNat_sub, add, BitVec.toNat_and, BitVec.toNat_ushiftRight, bias,
      Nat.shiftRight_eq_div_pow, show 2^4 = 16 by rfl, show ONE.toNat = 1082401 by rfl]
  have low : (x.toNat + 6*1082401) / 16 &&& 1082401 ≤ (1082401 : Nat) := Nat.and_le_right
  omega

/-- Split the low bit selected in this field from all higher fields. -/
private theorem split_mask (v m : Nat) :
    (v &&& (1 + 32*m)) = v % 2 + 32 * (v / 32 &&& m) := by
  have h := Nat.mod_add_div (v &&& (1+32*m)) (2^5)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow,
      show (1+32*m) % 2^5 = 1 by omega, show (1+32*m) / 2^5 = m by omega,
      Nat.and_one_is_mod, show 2^5 = 32 by rfl] at h
  omega

/-- One digit separates with no carry or borrow, independently of
the remaining packed word. Bias 6 reaches 16 exactly at age 10. -/
private theorem peel (x rest m : Nat) (hx : x ≤ 10) :
    parallel (x + 32*rest) (1 + 32*m) =
      min (x+1) 10 + 32 * parallel rest m := by
  unfold parallel
  rw [split_mask]
  have q : (x + 32*rest + 6*(1+32*m)) / 16 / 32 = (rest+6*m)/16 := by omega
  have lo : (x + 32*rest + 6*(1+32*m)) / 16 % 2 = (x+6)/16 := by
    rw [show x + 32*rest + 6*(1+32*m) = x+6 + 16*(2*(rest+6*m)) by omega,
        Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left]
    omega
  rw [q, lo]
  have bound : (rest+6*m)/16 &&& m ≤ m := Nat.and_le_right
  omega

private def pack (a b c d e : Nat) :=
  a + 32*(b + 32*(c + 32*(d + 32*(e + 32*0))))

theorem packed_update (x : Word) {a b c d e : Nat} (rep : x.toNat = pack a b c d e)
    (ha : a ≤ 10) (hb : b ≤ 10) (hc : c ≤ 10) (hd : d ≤ 10) (he : e ≤ 10) :
    (advance x).toNat =
      pack (min (a+1) 10) (min (b+1) 10) (min (c+1) 10) (min (d+1) 10) (min (e+1) 10) := by
  have bound : x.toNat < 2^25 := by unfold pack at rep; omega
  rw [natural x bound, rep, show 1082401 = pack 1 1 1 1 1 by rfl]
  unfold pack
  rw [peel _ _ _ ha, peel _ _ _ hb, peel _ _ _ hc, peel _ _ _ hd, peel _ _ _ he]
  rfl

private theorem read_field (x : Word) (i : Nat) :
    field x i = x.toNat / 2^(5*i) % 32 := by
  unfold field
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (31 : Word).toNat = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- Every legal raw word re-encodes exactly five independent saturating
increments. The result is a legal checkpoint (all fields now 1..10). -/
theorem independent (x : Word) (upper : x.toNat < 2^25)
    (valid : ∀ i < 5, field x i ≤ 10) :
    (advance x).toNat < 2^25 ∧
    ∀ i < 5, field (advance x) i = min (field x i + 1) 10 := by
  have rep : x.toNat = pack (field x 0) (field x 1) (field x 2) (field x 3) (field x 4) := by
    simp only [pack, read_field]
    omega
  have result := packed_update x rep (valid 0 (by decide)) (valid 1 (by decide))
    (valid 2 (by decide)) (valid 3 (by decide)) (valid 4 (by decide))
  unfold pack at result
  constructor
  · omega
  · intro i hi
    rw [read_field (advance x)]
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega

end Research.PackedClocks
#print axioms Research.PackedClocks.independent
