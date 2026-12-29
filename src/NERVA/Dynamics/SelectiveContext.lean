module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# How many different histories must affect a later answer?

Each observation associates one name with one answer. A deterministic
continuation can answer any query in the finite set of names, including
an explicit response for missing evidence. Only histories whose own
name is answered correctly earn credit. Divide this credit by the
number of queries for which the same state does not report missing
evidence. The sum is a lower bound on the number of different states
among those histories. The state may also be the entire function
mapping later queries to responses.
-/
@[expose] public section

namespace NERVA.Dynamics.SelectiveContext

open Finset

variable {Q A S : Type*} [DecidableEq A] [DecidableEq S]
    (names : Finset Q) (encode : Q × A → S) (ask : S → Q → A) (missing : A)

/-- A malformed continuation also counts against selectivity. -/
def answered (s : S) : Finset Q :=
  names.filter fun q => ask s q ≠ missing

/-- Each correct pairing in one state needs its own answered name. -/
theorem fibre_le (good : Finset (Q × A))
    (ok : ∀ i ∈ good, i.1 ∈ names ∧ i.2 ≠ missing ∧ ask (encode i) i.1 = i.2)
    (s : S) :
    #{i ∈ good | encode i = s} ≤ #(answered names ask missing s) := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro i hi
    obtain ⟨mem, eq⟩ := mem_filter.mp hi
    obtain ⟨q, h, yes⟩ := ok i mem
    exact mem_filter.mpr ⟨q, by rwa [← eq, yes]⟩
  · intro i hi j hj same
    obtain ⟨mi, ei⟩ := mem_filter.mp hi
    obtain ⟨mj, ej⟩ := mem_filter.mp hj
    refine Prod.ext same ?_
    change i.1 = j.1 at same
    rw [← (ok i mi).2.2, ← (ok j mj).2.2, ei, ej, same]

def credit (good : Finset (Q × A)) : ℚ :=
  ∑ i ∈ good, 1 / (#(answered names ask missing (encode i)) : ℚ)

/-- Each state accounts for at most one unit of credit, even when
the state space itself is infinite. -/
theorem credit_le_states (good : Finset (Q × A))
    (ok : ∀ i ∈ good, i.1 ∈ names ∧ i.2 ≠ missing ∧ ask (encode i) i.1 = i.2) :
    credit names encode ask missing good ≤ (#(good.image encode) : ℚ) := by
  let value := fun s => 1 / (#(answered names ask missing s) : ℚ)
  have mem : ∀ i ∈ good, encode i ∈ good.image encode := fun _ h => mem_image_of_mem _ h
  change (∑ i ∈ good, value (encode i)) ≤ _
  rw [← sum_fiberwise_of_maps_to mem]
  calc
    _ ≤ ∑ _s ∈ good.image encode, (1 : ℚ) := by
      refine sum_le_sum ?_
      intro s hs
      let g := good.filter fun i => encode i = s
      have bound : #g ≤ #(answered names ask missing s) :=
        fibre_le names encode ask missing good ok s
      have pos : 0 < #(answered names ask missing s) := by
        obtain ⟨i, hi, eq⟩ := mem_image.mp hs
        exact lt_of_lt_of_le (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, eq⟩⟩) bound
      calc
        _ = ∑ _i ∈ g, value s := by
          refine sum_congr rfl ?_
          intro i hi
          rw [(mem_filter.mp hi).2]
        _ = (#g : ℚ) / (#(answered names ask missing s) : ℚ) := by
          simp [value, div_eq_mul_inv]
        _ ≤ 1 := (div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast bound)
    _ = _ := by simp

/-- If the continuation only retains the associated answer, the credit
cannot exceed the number of distinct answers represented in the panel. -/
theorem ignores_name (good : Finset (Q × A)) (key : A → S)
    (ok : ∀ i ∈ good, i.1 ∈ names ∧ i.2 ≠ missing ∧ ask (key i.2) i.1 = i.2) :
    credit names (fun i => key i.2) ask missing good ≤ (#(good.image Prod.snd) : ℚ) := by
  refine le_trans (credit_le_states names (fun i => key i.2) ask missing good ok) ?_
  have h : good.image (fun i => key i.2) = (good.image Prod.snd).image key := by
    rw [image_image]
    rfl
  rw [h]
  exact_mod_cast card_image_le

omit [DecidableEq S] in
/-- Correct answers to the defined name and no other query earn full credit. -/
theorem full_credit [DecidableEq Q] (good : Finset (Q × A))
    (ok : ∀ i ∈ good, i.1 ∈ names ∧ i.2 ≠ missing ∧ ask (encode i) i.1 = i.2)
    (other : ∀ i ∈ good, ∀ q ∈ names, q ≠ i.1 → ask (encode i) q = missing) :
    credit names encode ask missing good = (#good : ℚ) := by
  calc
    _ = ∑ _i ∈ good, (1 : ℚ) := by
      refine sum_congr rfl ?_
      intro i hi
      obtain ⟨mem, ne, yes⟩ := ok i hi
      have singleton : answered names ask missing (encode i) = {i.1} := by
        ext q
        simp only [answered, mem_filter, mem_singleton]
        constructor
        · intro h
          exact of_not_not fun hq => h.2 (other i hi q h.1 hq)
        · rintro rfl
          exact ⟨mem, by rwa [yes]⟩
      simp [singleton]
    _ = _ := by simp

end NERVA.Dynamics.SelectiveContext
