import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! E9b. Conditional calculation for NERVA_Modell/research/examples/echo.rs,
echo/width.rs and echo/lesson.rs. The sample space is a uniform unordered
three-element subset of the sensory population. Uniform draws without
replacement give each subset six equally likely orders. This is a reference
distribution. A deterministic seed, nested prefixes and a particular image
require inspection of the actual wiring and emitted spikes.
-/
namespace Research.EchoField

section Counts
open Finset
variable {Sensor : Type} [DecidableEq Sensor] (pool active : Finset Sensor)

def contacts (k : ℕ) :=
  (pool.powersetCard 3).filter fun t => (t ∩ active).card = k

def recruited :=
  (pool.powersetCard 3).filter fun t => 2 ≤ (t ∩ active).card

private theorem recover {a b : Finset Sensor} (ha : a ⊆ active) (hb : b ⊆ pool \ active) :
    (a ∪ b) ∩ active = a ∧ (a ∪ b) \ active = b ∧ Disjoint a b := by
  have quiet : Disjoint b active :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hb h)).2 h'
  rw [union_inter_distrib_right, inter_eq_left.mpr ha, disjoint_iff_inter_eq_empty.mp quiet,
    union_empty, union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr ha,
    sdiff_eq_self_of_disjoint quiet, empty_union]
  exact ⟨rfl, rfl, quiet.symm.mono_left ha⟩

/-- Split each triple by active status. The inverse takes the disjoint
union of the chosen active and inactive inputs. -/
theorem count_contacts (sub : active ⊆ pool) (k : ℕ) (bound : k ≤ 3) :
    (contacts pool active k).card =
      active.card.choose k * (pool.card - active.card).choose (3-k) := by
  rw [← card_sdiff_of_subset sub, ← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_bij' (fun t _ => (t ∩ active, t \ active)) (fun p _ => p.1 ∪ p.2)
  · intro t h
    obtain ⟨⟨ht, size⟩, n⟩ := (show (t ⊆ pool ∧ t.card = 3) ∧ (t ∩ active).card = k by
      simpa only [contacts, mem_filter, mem_powersetCard] using h)
    have diff : t \ active ⊆ pool \ active := fun _ h => by
      obtain ⟨inside, outside⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨ht inside, outside⟩
    have := card_inter_add_card_sdiff t active
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, n⟩,
      mem_powersetCard.mpr ⟨diff, by change (t \ active).card = 3 - k; omega⟩⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_product, mem_powersetCard] at h
    obtain ⟨eq, _, disj⟩ := recover pool active h.1.1 h.2.1
    simp only [contacts, mem_filter, mem_powersetCard, eq, card_union_of_disjoint disj]
    exact ⟨⟨union_subset (h.1.1.trans sub) (h.2.1.trans sdiff_subset), by omega⟩, h.1.2⟩
  · intro t _
    exact (union_comm _ _).trans (sdiff_union_inter t active)
  · rintro ⟨a,b⟩ h
    simp only [mem_product, mem_powersetCard] at h
    obtain ⟨left, right, _⟩ := recover pool active h.1.1 h.2.1
    exact Prod.ext left right

theorem two_or_three :
    (recruited pool active).card =
      (contacts pool active 2).card + (contacts pool active 3).card := by
  have split : recruited pool active = contacts pool active 2 ∪ contacts pool active 3 := by
    ext t
    simp only [contacts, recruited, mem_union, mem_filter, mem_powersetCard]
    have h : (t ∩ active).card ≤ t.card := card_le_card inter_subset_left
    grind
  rw [split, card_union_of_disjoint]
  apply disjoint_left.mpr
  intro t h₂ h₃
  have := (mem_filter.mp h₂).2
  have := (mem_filter.mp h₃).2
  omega

theorem reference (sub : active ⊆ pool) (p : pool.card = 1152) (a : active.card = 80) :
    (contacts pool active 2).card = 3387520 ∧
    (contacts pool active 3).card = 82160 ∧
    (recruited pool active).card = 3469680 ∧
    (pool.powersetCard 3).card = 254140800 ∧
    ((recruited pool active).card : ℚ) / (pool.powersetCard 3).card = 14457 / 1058920 := by
  rw [two_or_three, count_contacts pool active sub 2 (by decide),
    count_contacts pool active sub 3 (by decide), card_powersetCard, p, a]
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- An ordered draw is a bijection from the three draw positions to
the chosen inputs. All permutations give the same total at equal weights. -/
def ordered (family : Finset (Finset Sensor)) :=
  ∑ t ∈ family, Fintype.card (Fin 3 ≃ ↥t)

theorem six_orders (family : Finset (Finset Sensor)) (three : ∀ t ∈ family, t.card = 3) :
    ordered family = family.card * 6 := by
  have six : ∀ t ∈ family, Fintype.card (Fin 3 ≃ ↥t) = 6 := by
    intro t ht
    have eq : Fintype.card (Fin 3) = Fintype.card ↥t := by
      rw [Fintype.card_fin, Fintype.card_coe, three t ht]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq eq), Fintype.card_fin]
    decide
  unfold ordered
  rw [sum_congr rfl six, sum_const, smul_eq_mul]

theorem ordered_reference (sub : active ⊆ pool) (p : pool.card = 1152) (a : active.card = 80) :
    ordered (recruited pool active) = 20818080 ∧ ordered (pool.powersetCard 3) = 1524844800 := by
  obtain ⟨_, _, hits, total, _⟩ := reference pool active sub p a
  have three : ∀ t ∈ pool.powersetCard 3, t.card = 3 :=
    fun _ h => (mem_powersetCard.mp h).2
  rw [six_orders (recruited pool active) (fun t h => three t (mem_filter.mp h).1),
    six_orders _ three, hits, total]
  decide

end Counts

/-! Ideal arithmetic, starting at rest, with no other input, zero
equilibrium and no previous refractory period. This does not certify
floating-point rounding or an active plastic output at any given motor.
-/
theorem coincidence (count : ℕ) :
    1 ≤ (count : ℝ) * (11 / 20) ↔ 2 ≤ count := by
  constructor
  · intro h
    by_contra small
    have h' : (count : ℝ) ≤ 1 := by exact_mod_cast (show count ≤ 1 by omega)
    linarith
  · intro h
    have h' : (2 : ℝ) ≤ count := by exact_mod_cast h
    linarith

/-- A single arrival in each of two volleys stays below threshold.
A cell that fired in the first volley is still refractory at the second. -/
theorem separated {lag : ℕ} (h : lag = 300 ∨ lag = 450) :
    (11 / 20 : ℝ) * Real.exp (-(lag : ℝ) / 300) + 11 / 20 < 1 ∧
      600 + 10 < (600 - lag) + 10 + 1000 := by
  have decay : Real.exp (-(lag : ℝ) / 300) < 1 / 2 := by
    rw [neg_div, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    have ge : (1 : ℝ) ≤ lag / 300 := by rcases h with rfl | rfl <;> norm_num
    linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr ge]
  exact ⟨by linarith, by omega⟩

/-- If a matching sensory event fires, its learned output can arrive at
readout. Confirmation timing below requires a chosen action and its copy.
The anchor spike is at 720 and reaches the motor at 730. -/
theorem timing {lag : ℕ} (h : lag = 300 ∨ lag = 450) :
    let cue := 600 - lag
    let direct := fun t : ℕ => t + 10
    let via := fun t : ℕ => direct t + 10
    let anchor := direct 720
    direct 600 = 610 ∧ via 600 = 620 ∧ via cue + lag = 620 ∧
    620 < 720 ∧ anchor = 730 ∧
    anchor - via 600 = 110 ∧ anchor - via cue = 110 + lag ∧
    (∀ t ∈ [direct cue, via cue, direct 600, via 600], t < anchor ∧ anchor < t + 800) := by
  simp only [List.mem_cons, List.not_mem_nil]
  grind

end Research.EchoField
