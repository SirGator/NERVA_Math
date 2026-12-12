import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! H107. Direct visual input at selected core sources, before recurrent
drive, membrane dynamics, plasticity and motor readout. One term per
channel assumes the actual selection is complete and excitatory. -/
namespace Research.TerminalBalance

abbrev Channel := Fin 256
abbrev Region := Fin 8

def region (c : Channel) : Region := ⟨c.val/32, by omega⟩

/-- This counts required channels, not the availability of source cells. -/
theorem per_region (r : Region) :
    (Finset.univ.filter fun c => region c = r).card = 32 := by
  let slot : Fin 32 → Channel := fun j => ⟨32*r.val+j.val, by omega⟩
  have inj : Function.Injective slot := by
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have block : (Finset.univ.filter fun c => region c = r) = Finset.univ.image slot := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro eq
      have h : c.val/32 = r.val := congrArg Fin.val eq
      exact ⟨⟨c.val%32, by omega⟩, Fin.ext (by simp only [slot]; omega)⟩
    · rintro ⟨i,rfl⟩
      apply Fin.ext
      simp only [region, slot]
      omega
  rw [block, Finset.card_image_of_injective _ inj]
  simp

noncomputable section
variable {C : Type} [Fintype C]

/-- At one port, rate is the common expected spike count per channel
over the interval, gain is the visual gain of its selected source. -/
def drive (rate gain : C → ℝ) := ∑ c, rate c * gain c

/-- Linearity for a finite distribution of counts. The identity also
holds for unnormalised weights and does not require independent channels. -/
theorem expected {Ω : Type} [Fintype Ω] (mass : Ω → ℝ) (counts : Ω → C → ℝ) (gain : C → ℝ) :
    (∑ w, mass w * drive (counts w) gain) =
    drive (fun c => ∑ w, mass w * counts w c) gain := by
  simp only [drive, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem shared (rate a b : C → ℝ) (same : ∀ c, a c = b c) :
    drive rate a = drive rate b := by rw [funext same]

theorem uniform (rate : C → ℝ) : drive rate (fun _ => 1) = ∑ c, rate c := by simp [drive]

/-- The measured gain profile gives a bound without a worst-case tolerance. -/
theorem weighted (rate a b : C → ℝ) (nonneg : ∀ c, 0 ≤ rate c) :
    |drive rate a - drive rate b| ≤ ∑ c, rate c * |a c - b c| := by
  rw [drive, drive, ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro c _
  rw [← mul_sub, abs_mul, abs_of_nonneg (nonneg c)]

theorem tolerance (rate a b : C → ℝ) (nonneg : ∀ c, 0 ≤ rate c)
    (ε : ℝ) (close : ∀ c, |a c - b c| ≤ ε) :
    |drive rate a - drive rate b| ≤ ε * ∑ c, rate c := by
  refine le_trans (weighted rate a b nonneg) ?_
  rw [mul_comm ε, Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (close c) (nonneg c)

/-- A shared profile may vary with channel. For unit reference set ref c = 1. -/
theorem pair_bound (rate a b ref : C → ℝ) (nonneg : ∀ c, 0 ≤ rate c)
    (ε : ℝ) (ha : ∀ c, |a c - ref c| ≤ ε) (hb : ∀ c, |b c - ref c| ≤ ε) :
    |drive rate a - drive rate b| ≤ 2*ε * ∑ c, rate c := by
  apply tolerance rate a b nonneg
  intro c
  rw [two_mul]
  have rev := hb c
  rw [abs_sub_comm] at rev
  exact le_trans (abs_sub_le _ (ref c) _) (add_le_add (ha c) rev)

/-- With one active channel and gains 1±ε, identical channel counts
do not force equality. For 0 < ε ≤ 1 both gains are nonnegative and
the factor two is attained. -/
theorem sharp (ε : ℝ) (h : 0 ≤ ε) :
    let rate : Channel → ℝ := fun c => if c = 0 then 1 else 0
    |drive rate (fun _ => 1+ε) - drive rate (fun _ => 1-ε)| = 2*ε * ∑ c, rate c := by
  have eq : 1+ε-(1-ε) = 2*ε := by ring
  simp [drive, eq, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h)]

/-- Two ports with 256 contacts and unit gain, but one samples only
the bright channel while the other samples only a silent channel. -/
theorem equal_size_only :
    let rate : Channel → ℝ := fun c => if c = 0 then 1 else 0
    let sample := fun c : Channel => drive (fun _ : Channel => rate c) (fun _ => 1)
    sample 0 = 256 ∧ sample 1 = 0 := by
  simp [uniform, Channel]

/-- An isolated threshold example. Equality of direct input alone says
nothing about equality of the extra recurrent term or threshold crossing. -/
example : ∃ direct x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ direct+x < 1 ∧ 1 ≤ direct+y := by
  exact ⟨1/2, 0, 1, by norm_num⟩

end
end Research.TerminalBalance
