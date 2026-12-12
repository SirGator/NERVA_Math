import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! E9d. Guided times are microseconds relative to a window start.
The marker is at zero. Each optional image can be represented by an empty
set. The blind test keeps its own fixed clock and has no weight updates.

Parameters come from NERVA_Modell/research/examples/echo.rs and
echo/{lesson,width}.rs. The strict bounds refer to NERVA/src/core/dynamics.rs,
src/development/confirmed.rs and src/learning/arrival_confirmation.rs.
The calculations distinguish nominal input IDs, emitted impulses, arrival
times and eligibility. Eligibility requires an actual impulse and a copy
at that motor. It alone guarantees neither a connection nor a weight gain.
-/
namespace Research.EchoDelay

def leads : List ℕ := [300, 700, 999, 1000, 1200, 3000]
def exampleTime (lead : ℕ) := lead + 300
def choice (lead : ℕ) := lead + 320
def copyTime (lead : ℕ) := lead + 420
def effect (lead : ℕ) := lead + 7700
def arrival (spike : ℕ) := spike + 10

/-- An eligible source spike has a hypothetical or actual arrival
strictly before the anchor, with age strictly below 800 at the anchor. -/
def eligible (lead spike : ℕ) : Prop :=
  arrival spike < arrival (copyTime lead) ∧
  arrival (copyTime lead) < arrival spike + 800

theorem clock (lead : ℕ) :
    arrival (exampleTime lead) = lead + 310 ∧
    arrival (arrival (exampleTime lead)) = choice lead ∧
    choice lead < copyTime lead ∧ arrival (copyTime lead) = lead + 430 ∧
    arrival (copyTime lead) < effect lead := by
  unfold arrival exampleTime choice copyTime effect
  omega

theorem confirmation (lead : ℕ) :
    (eligible lead 0 ↔ lead < 380) ∧
    (eligible lead (arrival 0) ↔ lead < 390) ∧
    eligible lead lead ∧ eligible lead (arrival lead) ∧
    eligible lead (exampleTime lead) ∧ eligible lead (arrival (exampleTime lead)) ∧
    ¬eligible lead (effect lead) ∧ ¬eligible lead (arrival (effect lead)) := by
  unfold eligible arrival exampleTime copyTime effect
  omega

/-- First coordinate is marker age on the direct path, second via a field
cell. Each coordinate is measured at the motor when the copy arrives. -/
theorem marker_ages :
    leads.map (fun d => (arrival (copyTime d) - arrival 0,
                          arrival (copyTime d) - arrival (arrival 0))) =
      [(720,710), (1120,1110), (1419,1409), (1420,1410), (1620,1610), (3420,3410)] := by
  decide

theorem tested_cutoffs {d : ℕ} (h : d ∈ leads) :
    300 ≤ d ∧ d ≤ 3000 ∧ effect d < 50000 ∧
    (eligible d 0 ↔ d = 300) ∧ (eligible d (arrival 0) ↔ d = 300) := by
  rw [(confirmation d).1, (confirmation d).2.1]
  simp only [leads, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold effect
  omega

/-- The CLI shifts the existing E9b schedule by d - 300, except the marker. -/
theorem implementation {d : ℕ} (h : d ∈ leads) :
    let shift := d - 300
    shift + 600 - 300 = d ∧ shift + 600 = exampleTime d ∧
    shift + 620 = choice d ∧ 720 + shift = copyTime d ∧ 8000 + shift = effect d := by
  have hd := (tested_cutoffs h).1
  unfold exampleTime choice copyTime effect
  omega

section Sensors
variable {S : Type} [DecidableEq S]

/-- Channels initially available. A scheduled sensor impulse has strength
1.2 against threshold 1. A blocked input does not restart the clock. -/
def available (prior shown : Finset S) (age : ℕ) : Finset S :=
  if age < 1000 then shown \ prior else shown

def cue (m c : Finset S) (d : ℕ) := available m c d

/-- At the example, use the cue spikes that actually occurred. -/
def demo (m c e : Finset S) (d : ℕ) :=
  available (cue m c d) (available m e (exampleTime d)) 300

theorem cue_loss (m c : Finset S) {d : ℕ} (h : d < 1000) :
    cue m c d = c \ m ∧ (cue m c d).card + (c ∩ m).card = c.card := by
  simp only [cue, available, ite_eq_left h]
  exact ⟨True.intro, Finset.card_sdiff_add_card_inter c m⟩

/-- A marker can still suppress the cue when it has already stopped
suppressing the example. The example then regains shared channels. -/
theorem phases (m c e : Finset S) (d : ℕ) :
    (d < 700 → cue m c d = c \ m ∧ demo m c e d = e \ (m ∪ c)) ∧
    (700 ≤ d → d < 1000 → cue m c d = c \ m ∧ demo m c e d = e \ (c \ m)) ∧
    (1000 ≤ d → cue m c d = c ∧ demo m c e d = e \ c) := by
  unfold demo cue available exampleTime
  simp only [ite_eq_left (show 300 < 1000 by decide)]
  refine ⟨fun h => ?_, fun h k => ?_, fun h => ?_⟩
  · rw [ite_eq_left (show d + 300 < 1000 by omega), ite_eq_left (show d < 1000 by omega)]
    refine ⟨rfl, ?_⟩
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  · rw [ite_eq_right (show ¬d + 300 < 1000 by omega), ite_eq_left k]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (show ¬d + 300 < 1000 by omega), ite_eq_right (by omega : ¬d < 1000)]
    exact ⟨rfl, rfl⟩

theorem shared_channel {m c e : Finset S} {i : S}
    (hm : i ∈ m) (hc : i ∈ c) (he : i ∈ e) (d : ℕ) :
    (i ∈ cue m c d ↔ 1000 ≤ d) ∧
    (i ∈ demo m c e d ↔ 700 ≤ d ∧ d < 1000) := by
  obtain ⟨early, middle, late⟩ := phases m c e d
  by_cases h : d < 700
  · rw [(early h).2, (early h).1]
    simp [hm, hc, show ¬1000 ≤ d by omega, h.not_ge]
  by_cases k : d < 1000
  · rw [(middle (by omega) k).2, (middle (by omega) k).1]
    simp [hm, he, k, k.not_ge, show 700 ≤ d by omega]
  rw [(late (by omega)).2, (late (by omega)).1]
  simp [hc, k, show 1000 ≤ d by omega]

/-- No example on the third step. A channel present in both marker and
cue can have neither spike in the confirmation window at 700 or 999. -/
theorem third_step {m c : Finset S} {i : S} (hm : i ∈ m) (hc : i ∈ c) (d : ℕ) :
    ((i ∈ m ∧ eligible d 0) ∨ (i ∈ cue m c d ∧ eligible d d)) ↔
      d < 380 ∨ 1000 ≤ d := by
  rw [(shared_channel hm hc hc d).1, (confirmation d).1]
  simp [hm, (confirmation d).2.2.1]

/-- Branch N. Without a marker the sensor sets are independent of the
lead. Equality of motor states would require a separate argument. -/
theorem no_marker (c e : Finset S) (d : ℕ) :
    cue ∅ c d = c ∧ demo ∅ c e d = e \ c := by
  simp [cue, demo, available]

theorem blind (c : Finset S) :
    cue ∅ c 300 = c ∧ demo ∅ c ∅ 300 = ∅ ∧
    choice 300 = 620 ∧ copyTime 300 = 720 ∧ effect 300 = 8000 := by
  simp [cue, demo, available, exampleTime, choice, copyTime, effect]

/-- Input sets less than 1000 apart have disjoint emitted IDs. -/
theorem disjoint_if_short (a b : Finset S) (age : ℕ) (h : age < 1000) :
    Disjoint a (available a b age) := by
  rw [available, ite_eq_left h]
  exact Finset.sdiff_disjoint.symm

def recruited (triple volley : Finset S) : Prop := 2 ≤ (triple ∩ volley).card

/-- Two disjoint volleys cannot each provide two of the same three
distinct inputs. This implication would fail with four contacts. -/
theorem disjoint_firing {t a b : Finset S} (ht : t.card = 3) (hab : Disjoint a b)
    (ha : recruited t a) (hb : recruited t b) : False := by
  have sub : (t ∩ a) ∪ (t ∩ b) ⊆ t :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have small := Finset.card_le_card sub
  have h : Disjoint (t ∩ a) (t ∩ b) :=
    hab.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [Finset.card_union_of_disjoint h] at small
  unfold recruited at ha hb
  omega

/-- The field's own refractory time cannot suppress a two-of-three hit
after sensor filtering. All field inputs have the same 10 µs delay. -/
theorem field_gaps {t : Finset S} (ht : t.card = 3) (m c e : Finset S) (d : ℕ) :
    (recruited t m → recruited t (cue m c d) → arrival 0 + 1000 ≤ arrival d) ∧
    (recruited t m → recruited t (demo m c e d) →
      arrival 0 + 1000 ≤ arrival (exampleTime d)) ∧
    ¬(recruited t (cue m c d) ∧ recruited t (demo m c e d)) := by
  refine ⟨fun hm hc => ?_, fun hm he => ?_, fun ⟨hc,he⟩ => ?_⟩
  · by_contra h
    unfold arrival at h
    exact disjoint_firing ht (disjoint_if_short m c d (by omega)) hm hc
  · by_contra h
    unfold arrival at h
    have sub : demo m c e d ⊆ available m e (exampleTime d) := by
      rw [demo, available, ite_eq_left (show 300 < 1000 by decide)]
      exact Finset.sdiff_subset
    exact disjoint_firing ht
      ((disjoint_if_short m e (exampleTime d) (by omega)).mono_right sub) hm he
  · exact disjoint_firing ht (disjoint_if_short (cue m c d)
      (available m e (exampleTime d)) 300 (by decide)) hc he

/-- A field cell recruited by both nominal images loses the second
volley below 1000. At the third step only marker and cue are present. -/
theorem third_step_field {t m c : Finset S} (ht : t.card = 3)
    (hm : recruited t m) (hc : recruited t c) (d : ℕ) :
    ((recruited t m ∧ eligible d (arrival 0)) ∨
      (recruited t (cue m c d) ∧ eligible d (arrival d))) ↔
      d < 390 ∨ 1000 ≤ d := by
  have cue_hit : recruited t (cue m c d) ↔ 1000 ≤ d := by
    constructor
    · intro h
      have age := (field_gaps ht m c ∅ d).1 hm h
      unfold arrival at age
      omega
    · intro h
      rwa [(phases m c ∅ d).2.2 h |>.1]
  rw [cue_hit, (confirmation d).2.1]
  simp [hm, (confirmation d).2.2.2.1]

end Sensors

/-! Exact real arithmetic at zero equilibrium with no extra inputs.
These inequalities are separate from an audit of f32 values, actual
image overlaps, candidate availability or motor decisions. -/

/-- Between the tested volleys the gap is at least 300. For a field
cell which is ready, even a previous voltage approaching 1 decays too
far for a single new 0.55 contact to reach threshold. -/
theorem threshold (n : ℕ) {gap v : ℝ} (hg : 300 ≤ gap) (lo : 0 ≤ v) (hi : v ≤ 1) :
    1 ≤ v * Real.exp (-gap / 300) + n * (11 / 20) ↔ 2 ≤ n := by
  have pos := Real.exp_pos (-gap / 300)
  have decay : Real.exp (-gap / 300) < 9 / 20 := by
    rw [neg_div, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    have bound := Real.exp_le_exp.mpr (show 1 ≤ gap / 300 by linarith)
    linarith [Real.exp_one_gt_d9]
  constructor
  · intro spike
    by_contra few
    have hn : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    linarith [mul_le_mul_of_nonneg_right hi pos.le]
  · intro many
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast many
    linarith [mul_nonneg lo pos.le]

/-- Synthetic isolated marker drive at the motor via field cells.
The input sum is fixed at 80 at time 20. No other input, reset,
bias or carry is assumed. The rival stays at zero. -/
noncomputable def residual (d : ℕ) : ℝ :=
  80 * Real.exp (-((choice d - arrival (arrival 0) : ℕ) : ℝ) / 300)

theorem ineligible_but_visible :
    ¬eligible 1200 (arrival 0) ∧ ¬eligible 3000 (arrival 0) ∧
    1 / 4 < residual 1200 ∧ 0 < residual 3000 ∧ residual 3000 < 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(confirmation 1200).2.1]
    decide
  · rw [(confirmation 3000).2.1]
    decide
  · have bound : Real.exp 5 < 320 := by
      rw [show (5 : ℝ) = 5 * (1 : ℝ) by norm_num,
          show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      have h := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : (5:ℕ) ≠ 0)
      linarith
    norm_num [residual, choice, arrival]
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    linarith
  · exact mul_pos (by norm_num) (Real.exp_pos _)
  · have bound : 320 < Real.exp 11 := by
      rw [show (11 : ℝ) = 11 * (1 : ℝ) by norm_num,
          show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide : (11:ℕ) ≠ 0)
      linarith
    norm_num [residual, choice, arrival]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith

end Research.EchoDelay
