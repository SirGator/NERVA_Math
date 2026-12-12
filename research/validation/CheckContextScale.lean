import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! E6. Distinguishing A,X from B,X using additional coincidence cells.

Each isolated pair starts at rest. Until section Directed, the two input
events have the same gain. There is no intermediate reset or other input,
and d is the fraction of the first potential remaining at the second event.
Only the threshold crossings at that event are read. All calculations concern
this rational model.
The counts treat cells as labelled and allow repeated input triples.
No assumptions about a sampler, synaptic learning or a particular run.
-/
namespace Research.ContextScale

open Finset

abbrev Port := Fin 26

def accuracy (p q u v : Port) : ℚ :=
  ((if p = u then 1 else 0) + (if q = v then 1 else 0)) / 2

/-- Equal effective inputs force at most one hit on two different targets.
Taking both inputs to be X gives the memoryless case. Residual charge
from different earlier actions can invalidate the equality premise. -/
theorem shared_bound {View : Type} (read : View → Port) {s t : View}
    (same : s = t) {u v : Port} (distinct : u ≠ v) :
    accuracy (read s) (read t) u v ≤ 1 / 2 := by
  subst t
  by_cases hu : read s = u
  · simp [accuracy, hu, distinct]
  · by_cases hv : read s = v <;> simp [accuracy, hu, hv, Ne.symm distinct]

def pulse (inputs : Finset Port) (p : Port) : ℚ :=
  if p ∈ inputs then 92/100 else 0

def potential (inputs : Finset Port) (a x : Port) (d : ℚ) :=
  d * pulse inputs a + pulse inputs x

def adjacent (d : ℚ) := 135/1000 ≤ d ∧ d ≤ 136/1000

theorem single (s : Finset Port) (a : Port) : pulse s a < 1 := by
  unfold pulse
  split <;> decide +kernel

theorem coincidence (s : Finset Port) (a x : Port) {d : ℚ} (h : adjacent d) :
    1 ≤ potential s a x d ↔ a ∈ s ∧ x ∈ s := by
  obtain ⟨lo, hi⟩ := h
  by_cases ha : a ∈ s <;> by_cases hx : x ∈ s <;>
    simp [potential, pulse, ha, hx] <;> linarith

theorem delayed (s : Finset Port) (a x : Port) {r : ℚ} (upper : r ≤ 19/1000) :
    potential s a x r < 1 := by
  unfold potential pulse
  split_ifs <;> linarith

theorem double_gap (s : Finset Port) (a x : Port) {d : ℚ} (h : adjacent d) :
    potential s a x (d*d) < 1 := by
  apply delayed
  obtain ⟨lo, hi⟩ := h
  have pos : 0 ≤ d := by linarith
  linarith [mul_le_mul hi hi pos (pos.trans hi)]

variable {n : ℕ} {a b x u v : Port} {d : ℚ}

def active (w : Fin n → Finset Port) (a x : Port) (d : ℚ) :=
  univ.filter fun i => 1 ≤ potential (w i) a x d

theorem mem_active (w : Fin n → Finset Port) (a x : Port) (hd : adjacent d) (i : Fin n) :
    i ∈ active w a x d ↔ a ∈ w i ∧ x ∈ w i := by
  simp [active, coincidence _ _ _ hd]

/-- More cells of this form cannot detect order by their final spikes. -/
theorem swapped (w : Fin n → Finset Port) (a x : Port) (hd : adjacent d) :
    active w a x d = active w x a d := by
  ext i
  rw [mem_active _ _ _ hd, mem_active _ _ _ hd, and_comm]

def triples : Finset (Finset Port) := univ.powersetCard 3

def exclusive (a b x : Port) :=
  ((univ.erase b).powersetCard 3).filter ({a, x} ⊆ ·)

def separating (a b x : Port) := exclusive a b x ∪ exclusive b a x

theorem mem_exclusive (s : Finset Port) :
    s ∈ exclusive a b x ↔ #s = 3 ∧ a ∈ s ∧ x ∈ s ∧ b ∉ s := by
  simp [exclusive, subset_erase, insert_subset_iff, and_assoc, and_left_comm, and_comm]

theorem separates (w : Fin n → Finset Port) (size : ∀ i, #(w i) = 3)
    (a b x : Port) (hd : adjacent d) :
    active w a x d ≠ active w b x d ↔ ∃ i, w i ∈ separating a b x := by
  rw [Ne, Finset.ext_iff, not_forall]
  apply exists_congr
  intro i
  rw [mem_active _ _ _ hd, mem_active _ _ _ hd, separating, mem_union,
    mem_exclusive, mem_exclusive, size]
  tauto

/-- One selective cell suffices for representability by a deterministic
readout. This is an existence criterion, with no training claim. -/
theorem decodable (w : Fin n → Finset Port) (size : ∀ i, #(w i) = 3)
    (a b x : Port) (hd : adjacent d) (distinct : u ≠ v) :
    (∃ read : Finset (Fin n) → Port,
      read (active w a x d) = u ∧ read (active w b x d) = v) ↔
      ∃ i, w i ∈ separating a b x := by
  rw [← separates w size _ _ _ hd]
  constructor
  · rintro ⟨read, hu, hv⟩ eq
    exact distinct (hu.symm.trans ((congrArg read eq).trans hv))
  · intro diff
    exact ⟨fun s => if s = active w a x d then u else v,
      ite_eq_left rfl, ite_eq_right (Ne.symm diff)⟩

/-- Enlarging the population preserves distinctions whenever the original
triples are retained. The readout may still be affected by the new inputs. -/
theorem retained {m : ℕ} (w : Fin n → Finset Port) (large : Fin m → Finset Port)
    (keep : ∀ i, ∃ j, large j = w i)
    (old : active w a x d ≠ active w b x d) :
    active large a x d ≠ active large b x d := by
  intro same
  apply old
  ext i
  obtain ⟨j, hj⟩ := keep i
  have eq := Finset.ext_iff.mp same j
  simpa only [active, mem_filter, mem_univ, true_and, hj] using eq

/-- With unit excitatory edges from each pattern to its corresponding
motor, one exclusive cell makes the intended activation strictly larger
than the overlap with its competitor. Apply in both directions for two
strict wins. The incident weights are hypotheses of this example. -/
theorem overlap_gap (w : Fin n → Finset Port) (hd : adjacent d)
    (witness : ∃ i, w i ∈ exclusive a b x) :
    #(active w a x d ∩ active w b x d) < #(active w a x d) := by
  obtain ⟨i, hi⟩ := witness
  obtain ⟨_, ha, hx, hb⟩ := (mem_exclusive _).mp hi
  refine card_lt_card ⟨inter_subset_left, ?_⟩
  intro sub
  have yes := (mem_active w a x hd i).mpr ⟨ha, hx⟩
  have no := (mem_inter.mp (sub yes)).2
  exact hb ((mem_active w b x hd i).mp no).1

theorem count_exclusive (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) :
    #(exclusive a b x) = 23 := by
  have two : #({a, x} : Finset Port) = 2 := by simp [ax]
  have sub : ({a, x} : Finset Port) ⊆ univ.erase b := by
    simp [insert_subset_iff, ab, Ne.symm bx]
  rw [exclusive, card_filter_powersetCard_subset _ _ _ sub (by omega),
    two, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
  decide

theorem count_separating (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) :
    #(separating a b x) = 46 := by
  have dis : Disjoint (exclusive a b x) (exclusive b a x) := by
    rw [disjoint_left]
    intro s ha hb
    exact (mem_exclusive s |>.mp ha).2.2.2 (mem_exclusive s |>.mp hb).2.1
  rw [separating, card_union_of_disjoint dis, count_exclusive ab ax bx,
    count_exclusive (Ne.symm ab) bx ax]

def populations (n : ℕ) := Fintype.piFinset fun _ : Fin n => triples

theorem count_populations (n : ℕ) : #(populations n) = 2600^n := by
  rw [populations, Fintype.card_piFinset_const, triples, card_powersetCard,
    card_univ, Fintype.card_fin]
  rfl

def misses (n : ℕ) (s : Finset (Finset Port)) :=
  (populations n).filter fun w => ∀ i, w i ∉ s

private theorem count_misses (n : ℕ) {s : Finset (Finset Port)} (sub : s ⊆ triples) :
    #(misses n s) = (2600 - #s)^n := by
  have eq : misses n s = Fintype.piFinset (fun _ : Fin n => triples \ s) := by
    ext w
    simp only [misses, mem_filter, populations, Fintype.mem_piFinset, mem_sdiff, forall_and]
  rw [eq, Fintype.card_piFinset_const, card_sdiff_of_subset sub,
    triples, card_powersetCard, card_univ, Fintype.card_fin]
  rfl

private theorem sub_triples : exclusive a b x ⊆ triples :=
  fun _ hs => mem_powersetCard.mpr ⟨subset_univ _, ((mem_exclusive _).mp hs).1⟩

/-- Exact number of assignments hiding the distinction. Under independent,
uniform triple draws the fraction would be (2554/2600)^n. -/
theorem count_collisions (n : ℕ) (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x)
    (hd : adjacent d) :
    #((populations n).filter fun w => active w a x d = active w b x d) = 2554^n := by
  have sub : separating a b x ⊆ triples := union_subset sub_triples sub_triples
  have eq : ((populations n).filter fun w => active w a x d = active w b x d) =
      misses n (separating a b x) := by
    ext w
    simp only [misses, mem_filter, populations, Fintype.mem_piFinset]
    apply and_congr_right
    intro hs
    have size : ∀ i, #(w i) = 3 := fun i => (mem_powersetCard.mp (hs i)).2
    simpa only [ne_eq, not_not, not_exists] using not_congr (separates w size a b x hd)
  rw [eq, count_misses n sub, count_separating ab ax bx]

/-- Inclusion-exclusion for assignments missing one or both witnesses
required by the two strict overlap comparisons. -/
theorem count_missing_side (n : ℕ) (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) :
    #(misses n (exclusive a b x) ∪ misses n (exclusive b a x)) + 2554^n = 2 * 2577^n := by
  have both : misses n (exclusive a b x) ∩ misses n (exclusive b a x) =
      misses n (separating a b x) := by
    ext w
    simp only [mem_inter, misses, mem_filter, separating, mem_union, not_or, forall_and]
    tauto
  have sub : separating a b x ⊆ triples := union_subset sub_triples sub_triples
  have total := card_union_add_card_inter (misses n (exclusive a b x)) (misses n (exclusive b a x))
  rw [both, count_misses n sub, count_separating ab ax bx,
    count_misses n sub_triples, count_misses n sub_triples,
    count_exclusive ab ax bx, count_exclusive (Ne.symm ab) bx ax] at total
  rw [two_mul]
  exact total

/-! E6c. One motor at one sample, conditional on the actual input history.
Only the added cells' outgoing weights are scaled. The term base includes
direct inputs and residual charge at this sample. Its value can vary with
the preceding choices. Numerical and integration errors need a separate
bound. The following calculations do not couple different trajectories. -/

def gain (width : ℕ) : ℚ :=
  if width ≤ 256 then 1 else 256 / (width : ℚ)

def drive (base : ℚ) (cells : Finset (Fin n)) (w : Fin n → ℚ) : ℚ :=
  base + ∑ i ∈ cells, gain n * w i

theorem unchanged (small : n ≤ 256) (base : ℚ) (cells : Finset (Fin n)) (w : Fin n → ℚ) :
    drive base cells w = base + ∑ i ∈ cells, w i := by
  simp [drive, gain, small]

private theorem cancel_width (wide : 256 ≤ n) : gain n * (n : ℚ) = 256 := by
  rcases wide.eq_or_lt with rfl | lt
  · simp [gain]
  · rw [gain, ite_eq_right (not_le.mpr lt), div_mul_cancel₀]
    exact Nat.cast_ne_zero.mpr (by omega)

/-- Exact cancellation for a sum proportional to the population width.
This hypothesis is about the incoming sum at the motor, not a cell count. -/
theorem scaled_linear (wide : 256 ≤ n) (base rate : ℚ)
    (cells : Finset (Fin n)) (w : Fin n → ℚ)
    (linear : ∑ i ∈ cells, w i = n * rate) :
    drive base cells w = base + 256 * rate := by
  rw [drive, ← mul_sum, linear, ← mul_assoc, cancel_width wide]

/-- A sufficient per-port bound for avoiding a false key. Equality at
the actuator threshold is quiet. Apply to all ports to establish silence. -/
theorem quiet (wide : 256 ≤ n) {base rate error measured : ℚ}
    (cells : Finset (Fin n)) (w : Fin n → ℚ)
    (cap : ∑ i ∈ cells, w i ≤ n * rate)
    (upper : measured ≤ drive base cells w + error)
    (budget : base + 256 * rate + error ≤ 1/4) : measured ≤ 1/4 := by
  have pos : 0 ≤ gain n := by
    unfold gain
    split
    · exact zero_le_one
    · exact div_nonneg (by decide +kernel) (Nat.cast_nonneg _)
  have limit := mul_le_mul_of_nonneg_left cap pos
  rw [← mul_assoc, cancel_width wide] at limit
  rw [drive, ← mul_sum] at upper
  linarith

/-- At width 16384, at most nine unit-bounded excitatory arrivals fit
alongside the specified direct and error budgets. This is a sufficient
test on a sample, without assumptions on how many cells usually fire. -/
theorem nine_inputs {base measured : ℚ} (cells : Finset (Fin 16384)) (w : Fin 16384 → ℚ)
    (few : #cells ≤ 9) (unit : ∀ i ∈ cells, w i ≤ 1)
    (direct : base ≤ 13/128) (upper : measured ≤ drive base cells w + 1/128) :
    measured ≤ 1/4 := by
  apply quiet (rate := 9/16384) (by decide) cells w _ upper
  · linarith
  · have size : (#cells : ℚ) ≤ 9 := by exact_mod_cast few
    have total := sum_le_sum unit
    rw [sum_const, nsmul_eq_mul, mul_one] at total
    exact total.trans (size.trans (by decide +kernel))

-- Ten unit arrivals with the same direct drive can exceed the threshold
-- even with zero measurement error.
example : (1/4 : ℚ) < 13/128 + gain 16384 * 10 := by decide +kernel

/-! E6d. Each cell has one strong input and an unordered pair of weak
inputs. Directionality concerns only the spikes at the second event.
Either set of active cells, or both, can be empty. -/
namespace Directed

abbrev Wiring := Σ _ : Port, Finset Port

def weakPairs (strong : Port) := (univ.erase strong).powersetCard 2
def choices : Finset Wiring := univ.sigma weakPairs

theorem mem_choices (w : Wiring) : w ∈ choices ↔ w.1 ∉ w.2 ∧ #w.2 = 2 := by
  simp [choices, weakPairs, subset_erase]

def pulse (w : Wiring) (p : Port) : ℚ :=
  if p = w.1 then 92/100 else if p ∈ w.2 then 84/100 else 0

def potential (w : Wiring) (a x : Port) (d : ℚ) := d * pulse w a + pulse w x

theorem single (w : Wiring) (a : Port) : pulse w a < 1 := by
  unfold pulse
  split_ifs <;> decide +kernel

theorem coincidence (w : Wiring) (diff : a ≠ x) (hd : adjacent d) :
    1 ≤ potential w a x d ↔ w.1 = x ∧ a ∈ w.2 := by
  obtain ⟨lo, hi⟩ := hd
  by_cases hx : x = w.1
  · have ha : a ≠ w.1 := by rwa [← hx]
    by_cases weak : a ∈ w.2 <;> simp [potential, pulse, hx, ha, weak] <;> linarith
  · simp only [potential, pulse, hx, Ne.symm hx, false_and, ite_false, iff_false, not_le]
    split_ifs <;> linarith

theorem strict_crossing (w : Wiring) (diff : a ≠ x) (hd : adjacent d)
    (spike : 1 ≤ potential w a x d) : 1 < potential w a x d := by
  obtain ⟨strong, weak⟩ := (coincidence w diff hd).mp spike
  simp [potential, pulse, strong, weak, diff]
  linarith [hd.1]

theorem delayed (w : Wiring) (a x : Port) {r : ℚ} (upper : r ≤ 19/1000) :
    potential w a x r < 1 := by
  unfold potential pulse
  split_ifs <;> linarith

def active (w : Fin n → Wiring) (a x : Port) (d : ℚ) :=
  univ.filter fun i => 1 ≤ potential (w i) a x d

theorem delayed_empty (w : Fin n → Wiring) (a x : Port) {r : ℚ} (upper : r ≤ 19/1000) :
    active w a x r = ∅ := by
  ext i
  simp [active, (delayed (w i) a x upper).not_ge]

theorem swapped_disjoint (w : Fin n → Wiring) (diff : a ≠ x) (hd : adjacent d) :
    Disjoint (active w a x d) (active w x a d) := by
  apply disjoint_left.mpr
  intro i forward backward
  have hx := ((coincidence _ diff hd).mp (mem_filter.mp forward).2).1
  have ha := ((coincidence _ diff.symm hd).mp (mem_filter.mp backward).2).1
  exact diff (ha.symm.trans hx)

theorem count_choices : #choices = 7800 := by
  simp [choices, card_sigma, weakPairs, card_erase_of_mem, Port]
  decide

/-- For a fixed ordered pair, 24 of the 7800 wirings fire. The fraction
is a probability only when the wiring is drawn uniformly. -/
theorem coverage (diff : a ≠ x) (hd : adjacent d) :
    (#(choices.filter fun w => 1 ≤ potential w a x d) : ℚ) / #choices = 1/325 := by
  have eq : (choices.filter fun w => 1 ≤ potential w a x d) =
      ({x} : Finset Port).sigma (fun y => (weakPairs y).filter ({a} ⊆ ·)) := by
    ext w
    simp only [mem_filter, choices, mem_sigma, mem_univ, true_and, mem_singleton,
      singleton_subset_iff]
    rw [coincidence w diff hd]
    tauto
  have sub : ({a} : Finset Port) ⊆ univ.erase x := by simp [diff]
  rw [count_choices, eq, card_sigma, sum_singleton, weakPairs,
    card_filter_powersetCard_subset _ _ _ sub (by simp), card_singleton,
    card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  decide +kernel

end Directed
end Research.ContextScale
