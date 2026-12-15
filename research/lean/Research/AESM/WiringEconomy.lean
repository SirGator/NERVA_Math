module

public import Research.AESM.DynamicGeometry

@[expose] public section

/-! LR-0077. Contact construction and upkeep in integer model units.
Wiring demand is separate from delivered charge and functional effect. -/
namespace Research.AESM.WiringEconomy

open DynamicGeometry

def contact (epochs length : ℕ) := 8 + length + epochs * (1 + length)

def demand (epochs hops totalLength extra : ℕ) :=
  (8 + epochs)*hops + (1 + epochs)*totalLength + extra

theorem path_bill {I : Type*} [Fintype I] (epochs extra : ℕ) (len : I → ℕ) :
    ∑ i, contact epochs (len i) + extra =
      demand epochs (Fintype.card I) (∑ i, len i) extra := by
  have split : ∀ i, contact epochs (len i) = (8 + epochs) + (1+epochs) * len i :=
    fun i => by unfold contact; ring
  simp only [split,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,← Finset.mul_sum,demand]
  ring

theorem rounded_triangle (x y z : Point) :
    ⌈dist x z⌉₊ ≤ ⌈dist x y⌉₊ + ⌈dist y z⌉₊ := by
  apply Nat.ceil_le.mpr
  push_cast
  exact (dist_triangle x y z).trans (add_le_add (Nat.le_ceil _) (Nat.le_ceil _))

theorem direct_saving (x y z : Point) (epochs : ℕ) :
    contact epochs ⌈dist x z⌉₊ + (8+epochs) ≤
      contact epochs ⌈dist x y⌉₊ + contact epochs ⌈dist y z⌉₊ := by
  have h := rounded_triangle x y z
  have h' := Nat.mul_le_mul_left epochs h
  simp only [contact,mul_add,mul_one] at *
  omega

/-- At equal summed quantized length, the exact excess of other
charges that reverses the construction and maintenance advantage. -/
theorem reversed_saving (epochs len directExtra relayExtra : ℕ) :
    demand epochs 2 len relayExtra < demand epochs 1 len directExtra ↔
      8 + epochs + relayExtra < directExtra := by
  unfold demand
  rw [mul_two,mul_one]
  omega

/-- Utility is an external nonnegative observation. Positive costs are
required even for zero response. -/
theorem break_even {a b c d : ℝ} (pos : 0 < c) (other : 0 < d) :
    a/c < b/d ↔ a*d < b*c := div_lt_div_iff₀ pos other

theorem costly_preferred :
    ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ 0 < c ∧ c < d ∧ (a:ℝ)/c < (b:ℝ)/d :=
  ⟨1,3,2,4,by norm_num⟩

end Research.AESM.WiringEconomy
