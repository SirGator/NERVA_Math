import Token.Memory.ContinuousDynamics

/-!
# H100 · Fixed input populations

A token reaches the system only through its receptor pattern. A fixed map
does not depend on the trained transition. All arithmetic here is real.
-/

namespace NERVA.Token.FixedInput

open ContinuousDynamics

noncomputable section

variable {V I Z Y : Type}

def energy [Fintype I] (x : I → ℝ) : ℝ := ∑ i, x i ^ 2

/-- C. One receptor per token. -/
def oneHot [DecidableEq V] (v : V) : V → ℝ := Pi.single v 1

theorem oneHot_injective [DecidableEq V] : Function.Injective (oneHot (V := V)) := by
  intro u v h
  by_contra ne
  simpa [oneHot, Pi.single_apply, ne] using congrFun h u

theorem oneHot_energy [Fintype V] [DecidableEq V] (v : V) : energy (oneHot v) = 1 := by
  simp [energy, oneHot, Pi.single_apply]

/-- The experimental placement leaves gaps when there are spare receptors. -/
def slot {n w : ℕ} (width : n ≤ w) (i : Fin n) : Fin w :=
  ⟨i.val * w / n, by
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    rw [Nat.div_lt_iff_lt_mul hn, Nat.mul_comm w n]
    exact Nat.mul_lt_mul_of_pos_right i.isLt (hn.trans_le width)⟩

theorem spaced_injective {n w : ℕ} (width : n ≤ w) :
    Function.Injective (oneHot ∘ slot width) := by
  apply oneHot_injective.comp
  apply StrictMono.injective
  intro i j hi
  change i.val * w / n < j.val * w / n
  apply (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt i.isLt)).mpr
  rw [Nat.succ_mul]
  exact (Nat.add_le_add (Nat.div_mul_le_self _ _) width).trans
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hi)

section Signed

variable [DecidableEq I]

/-- D and E can both vary the support and the positive subset by token. -/
def signed (a : ℝ) (support positive : Finset I) (i : I) : ℝ :=
  if i ∈ support then (if i ∈ positive then a else -a) else 0

theorem signed_energy [Fintype I] (a : ℝ) (s p : Finset I) :
    energy (signed a s p) = (s.card : ℝ) * a ^ 2 := by
  have sq (i : I) : signed a s p i ^ 2 = if i ∈ s then a ^ 2 else 0 := by
    by_cases h : i ∈ p <;> by_cases hs : i ∈ s <;> simp [signed, h, hs]
  simp only [energy, sq, ← Finset.sum_filter]
  simp

/-- D. Balanced signs restrict the number of patterns to a binomial coefficient.
The equivalence concerns existence, independently of the assignment in a run. -/
theorem signed_capacity [Fintype V] {a : ℝ} (ha : 0 < a) (s : Finset I) (k : ℕ) :
    (∃ select : V → ↥(s.powersetCard k),
      Function.Injective (fun v => signed a s (select v).val)) ↔
      Fintype.card V ≤ s.card.choose k := by
  rw [← Finset.card_powersetCard, ← Fintype.card_coe,
      ← Function.Embedding.nonempty_iff_card_le]
  constructor
  · rintro ⟨sel, h⟩
    exact ⟨⟨sel, fun _ _ e => h (congrArg (fun p => signed a s p.val) e)⟩⟩
  · rintro ⟨sel⟩
    refine ⟨sel, fun u v h => sel.injective (Subtype.ext ?_)⟩
    ext i
    have pos (p : ↥(s.powersetCard k)) : i ∈ p.val ↔ 0 < signed a s p.val i := by
      by_cases hi : i ∈ p.val
      · simp [signed, hi, (Finset.mem_powersetCard.mp p.property).1 hi, ha]
      · by_cases hs : i ∈ s <;> simp [signed, hi, hs, ha.le]
    dsimp only at h
    rw [pos, pos, h]

end Signed

/-- F. Static reference only. The argument is the deviation from grey 1/2. -/
def onOff (d : ℝ) (on : Bool) : ℝ := max 0 (if on then d else -d)

theorem onOff_law (d : ℝ) :
    (∀ b, 0 ≤ onOff d b) ∧ onOff d true - onOff d false = d ∧
    energy (onOff d) = d ^ 2 := by
  refine ⟨fun _ => le_max_left _ _, ?_⟩
  rcases le_total 0 d with h | h <;>
    simp [energy, onOff, h]

def receptors (grey : I → ℝ) (i : I × Bool) : ℝ := onOff (grey i.1 - 1/2) i.2

theorem receptor_reconstruction (grey : I → ℝ) (i : I) :
    receptors grey (i, true) - receptors grey (i, false) + 1/2 = grey i := by
  simp only [receptors, (onOff_law _).2.1, sub_add_cancel]

theorem receptor_energy [Fintype I] (grey : I → ℝ) :
    energy (receptors grey) = energy (fun i => grey i - 1/2) := by
  unfold energy
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => (onOff_law (grey i - 1/2)).2.2

def unit [Fintype I] (x : I → ℝ) (i : I) : ℝ := x i / Real.sqrt (energy x)

theorem unit_energy [Fintype I] (x : I → ℝ) (h : 0 < energy x) : energy (unit x) = 1 := by
  unfold energy unit
  simp only [div_pow, ← Finset.sum_div, Real.sq_sqrt h.le]
  exact div_self h.ne'

/-- At binary grey levels the norm is common, so unit scaling preserves the
reconstruction. For general grey levels that norm may depend on the pattern. -/
theorem binary_recovery [Fintype I] (grey : I → ℝ) (binary : ∀ i, grey i = 0 ∨ grey i = 1)
    (i : I) :
    let r := unit (receptors grey)
    Real.sqrt (Fintype.card I / 4 : ℝ) * (r (i, true) - r (i, false)) + 1/2 = grey i := by
  have sq (j : I) : (grey j - 1/2) ^ 2 = 1/4 := by
    rcases binary j with h | h <;> norm_num [h]
  have eq : energy (receptors grey) = (Fintype.card I / 4 : ℝ) := by
    rw [receptor_energy]
    simp only [energy, sq]
    simp [div_eq_mul_inv]
  have : Nonempty I := ⟨i⟩
  have pos : 0 < Real.sqrt (Fintype.card I / 4 : ℝ) := by positivity
  simp only [unit, eq, ← sub_div, mul_div_cancel₀ _ pos.ne']
  exact receptor_reconstruction grey i

/-- The entire stimulus schedule may depend on the pattern, never separately
on the token ID. This includes a common prefix, delays and arbitrary probes. -/
theorem indistinguishable (m : System Z (I → ℝ) Y) (z : Z)
    (encode : V → I → ℝ) (schedule : (I → ℝ) → List (Event (I → ℝ)))
    {u v : V} (same : encode u = encode v) :
    m.atTick z (schedule (encode u)) = m.atTick z (schedule (encode v)) ∧
    m.run z (schedule (encode u)) = m.run z (schedule (encode v)) := by
  rw [same]
  exact ⟨rfl, rfl⟩

/-- A fixed unit input alone gives no invariant state across trained gains. -/
theorem changed_transition {a b : ℝ} (h : a ≠ b) :
    let m (g : ℝ) : System ℝ ℝ ℝ := ⟨fun z x => z + g * x, id⟩
    (m a).advance 0 1 ≠ (m b).advance 0 1 := by
  simpa using h

end
end NERVA.Token.FixedInput
