module

public import Research.Selectivity.ContactExchange
public import Research.Temporal.Integration

@[expose] public section

/-! LR-0078. Additive excitatory impulses and pure leak from rest until
a first spike. Arrival gaps are measured backward from impulse three. -/
namespace Research.Selectivity.WeakInputs

open ContactExchange Temporal.Integration

noncomputable def atThird (a b c g h : ℝ) :=
  a * Real.exp (-g/4000) + b * Real.exp (-h/4000) + c

theorem three_required {I : Type*} [Fintype I] (charge : I → ℝ)
    (limit : ∀ i, charge i ≤ 0.4) (fire : 1 ≤ ∑ i, charge i) :
    3 ≤ Fintype.card I := by
  have bound := coincidence_floor charge (residual:=0) limit
    (show 1 ≤ 0 + ∑ i, charge i by rw [zero_add]; exact fire)
  by_contra! h
  have few : (Fintype.card I : ℝ) ≤ 2 := by exact_mod_cast (show Fintype.card I ≤ 2 by omega)
  linarith

theorem sufficient {a b c g h : ℝ}
    (one : 0.36 ≤ a) (two : 0.36 ≤ b) (three : 0.36 ≤ c)
    (left : g ≤ 400) (right : h ≤ 400) : 1 ≤ atThird a b c g h := by
  have x : 0.9 ≤ Real.exp (-g/4000) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have y : 0.9 ≤ Real.exp (-h/4000) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  unfold atThird
  linarith [mul_le_mul one x (by norm_num) (by linarith),
    mul_le_mul two y (by norm_num) (by linarith)]

theorem short_starter {d : ℝ} (close : d ≤ 0.5) :
    0.36 ≤ 0.4 * attenuation d := by
  unfold attenuation
  linarith [Real.add_one_le_exp (-d/5)]

theorem spatial_triplet {x y z g h : ℝ}
    (dx : x ≤ 0.5) (dy : y ≤ 0.5) (dz : z ≤ 0.5)
    (left : g ≤ 400) (right : h ≤ 400) :
    1 ≤ atThird (0.4*attenuation x) (0.4*attenuation y) (0.4*attenuation z) g h :=
  sufficient (short_starter dx) (short_starter dy) (short_starter dz) left right

theorem synchronous_only :
    1 ≤ atThird 0.4 0.4 0.4 0 0 ∧ atThird 0.4 0.4 0.4 4000 4000 < 1 := by
  have lower := Real.add_one_le_exp 1
  have upper : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  norm_num [atThird]
  linarith

/-- Redundant transmission by four simultaneous weak inputs. Removing
all always silences the isolated response, removing any one need not. -/
theorem no_individual_necessity (j : Fin 4) :
    1 ≤ ∑ _i ∈ Finset.univ.erase j, (0.4:ℝ) := by
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _)]
  norm_num

end Research.Selectivity.WeakInputs
