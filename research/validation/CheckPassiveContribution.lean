import Mathlib

/-!
First spike difference at a single target. Each batch represents a common
decision time. The only input removed in the counterfactual is the signed
contribution of one contact. Elapsed time, threshold, resets, refractory
status and other forcing agree until the first different decision.
-/
namespace Research.PassiveContribution
noncomputable section

structure Batch where
  time : ℕ
  decay : ℝ
  drive : ℝ
  common : ℝ
  contact : ℝ
  refractory : Bool
  threshold : ℝ
  reset : ℝ

namespace Batch

/-- Passive evolution always runs. Refractoriness gates the arrivals. -/
def pre (b : Batch) (v input : ℝ) : ℝ :=
  b.decay * v + b.drive + if b.refractory then 0 else b.common + input

def amount (b : Batch) (c : ℝ) : ℝ :=
  b.decay * c + if b.refractory then 0 else b.contact

def fires (b : Batch) (z : ℝ) : Bool :=
  decide (b.refractory = false ∧ b.threshold ≤ z)

def post (b : Batch) (z : ℝ) : ℝ := if b.fires z then b.reset else z

def carry (b : Batch) (z c : ℝ) : ℝ := if b.fires z then 0 else b.amount c

/-- The locally reconstructed voltage equals the physically blocked
voltage before the reset decision, even in a refractory batch. -/
theorem reconstruct (b : Batch) {v u c : ℝ} (h : v - u = c) :
    b.pre v b.contact - b.amount c = b.pre u 0 := by
  rw [← h]
  unfold pre amount
  split <;> ring

/-- A common spike resets both voltages to the same value. With no
spike the voltage difference is exactly the decayed signed sum. -/
theorem invariant (b : Batch) {v u c : ℝ} (h : v - u = c)
    (same : b.fires (b.pre v b.contact) = b.fires (b.pre u 0)) :
    b.post (b.pre v b.contact) - b.post (b.pre u 0) =
      b.carry (b.pre v b.contact) c := by
  unfold post carry
  rw [same]
  split
  · exact sub_self _
  · linarith [b.reconstruct h]

/-- At equality the cell fires. The strict and non-strict sides of the
intervals matter for a threshold tie. -/
theorem lost_iff (b : Batch) (z s : ℝ) :
    (b.fires z = true ∧ b.fires (z - s) = false) ↔
      b.refractory = false ∧ z - s < b.threshold ∧ b.threshold ≤ z := by
  simp only [fires, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨a,t⟩,neg⟩
    exact ⟨a, lt_of_not_ge (fun h => neg ⟨a,h⟩), t⟩
  · rintro ⟨a,l,t⟩
    exact ⟨⟨a,t⟩, fun h => l.not_ge h.2⟩

theorem added_iff (b : Batch) (z s : ℝ) :
    (b.fires z = false ∧ b.fires (z - s) = true) ↔
      b.refractory = false ∧ z < b.threshold ∧ b.threshold ≤ z - s := by
  simp only [fires, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨neg,⟨a,t⟩⟩
    exact ⟨a, lt_of_not_ge (fun h => neg ⟨a,h⟩), t⟩
  · rintro ⟨a,l,t⟩
    exact ⟨fun h => l.not_ge h.2, ⟨a,t⟩⟩

theorem exciting (b : Batch) {z s : ℝ} (sign : 0 ≤ s)
    (different : b.fires z ≠ b.fires (z - s)) :
    b.fires z = true ∧ b.fires (z - s) = false := by
  cases h : b.fires z <;> cases g : b.fires (z - s)
  · exact (different (h.trans g.symm)).elim
  · have ⟨_,l,t⟩ := (b.added_iff z s).mp ⟨h,g⟩
    linarith
  · exact ⟨rfl,rfl⟩
  · exact (different (h.trans g.symm)).elim

theorem inhibiting (b : Batch) {z s : ℝ} (sign : s ≤ 0)
    (different : b.fires z ≠ b.fires (z - s)) :
    b.fires z = false ∧ b.fires (z - s) = true := by
  cases h : b.fires z <;> cases g : b.fires (z - s)
  · exact (different (h.trans g.symm)).elim
  · exact ⟨rfl,rfl⟩
  · have ⟨_,l,t⟩ := (b.lost_iff z s).mp ⟨h,g⟩
    linarith
  · exact (different (h.trans g.symm)).elim

/-- A strict margin makes a single threshold decision insensitive to
a bounded voltage error. No bound on runtime rounding is assumed. -/
theorem robust (b : Batch) {exactV approxV ε : ℝ}
    (error : |approxV - exactV| ≤ ε) (margin : ε < |exactV - b.threshold|) :
    b.fires approxV = b.fires exactV := by
  obtain ⟨lo,hi⟩ := abs_le.mp error
  have far : b.threshold ≤ approxV ↔ b.threshold ≤ exactV := by
    rcases le_total b.threshold exactV with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at margin
      exact iff_of_true (by linarith) h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at margin
      exact iff_of_false (by linarith) (by linarith)
  simp only [fires, far]

end Batch

/-- Time and signed change in the blocked branch at this target. -/
abbrev Change := ℕ × ℤ

def compareCells : List Batch → ℝ → ℝ → Option Change
  | [], _, _ => none
  | b :: rest, v, u =>
    let z := b.pre v b.contact
    let y := b.pre u 0
    if b.fires z = b.fires y then
      compareCells rest (b.post z) (b.post y)
    else some (b.time, if b.fires z then -1 else 1)

def predict : List Batch → ℝ → ℝ → Option Change
  | [], _, _ => none
  | b :: rest, v, c =>
    let z := b.pre v b.contact
    if b.fires z = b.fires (z - b.amount c) then
      predict rest (b.post z) (b.carry z c)
    else some (b.time, if b.fires z then -1 else 1)

/-- Both procedures stop immediately at the first discrepancy. No
dynamical agreement is needed for events after that observation. -/
theorem first (events : List Batch) {v u c : ℝ} (h : v - u = c) :
    predict events v c = compareCells events v u := by
  induction events generalizing v u c with
  | nil => rfl
  | cons b rest ih =>
    rw [predict, compareCells]
    rw [b.reconstruct h]
    split
    · rename_i same
      exact ih (b.invariant h same)
    · rfl

theorem fresh (events : List Batch) (v : ℝ) :
    predict events v 0 = compareCells events v v :=
  first events (sub_self v)

/-- With fixed polarity and nonnegative leak factors, an excitatory
contact can only cause a lost spike at first divergence. -/
theorem excitatory_first {events : List Batch} {v c : ℝ} {t : ℕ} {d : ℤ}
    (h : ∀ b ∈ events, 0 ≤ b.decay ∧ 0 ≤ b.contact) (start : 0 ≤ c)
    (found : predict events v c = some (t,d)) : d = -1 := by
  induction events generalizing v c with
  | nil => simp [predict] at found
  | cons b rest ih =>
    obtain ⟨leak,signal⟩ := h b (by simp)
    have nonneg : 0 ≤ b.amount c := by
      unfold Batch.amount
      exact add_nonneg (mul_nonneg leak start) (by split <;> first | exact signal | exact le_rfl)
    rw [predict] at found
    split at found
    · refine ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) ?_ found
      unfold Batch.carry
      split <;> first | exact nonneg | exact le_rfl
    · rename_i diff
      rw [(b.exciting nonneg diff).1] at found
      simpa using (Prod.mk.inj (Option.some.inj found)).2.symm

theorem inhibitory_first {events : List Batch} {v c : ℝ} {t : ℕ} {d : ℤ}
    (h : ∀ b ∈ events, 0 ≤ b.decay ∧ b.contact ≤ 0) (start : c ≤ 0)
    (found : predict events v c = some (t,d)) : d = 1 := by
  induction events generalizing v c with
  | nil => simp [predict] at found
  | cons b rest ih =>
    obtain ⟨leak,signal⟩ := h b (by simp)
    have nonpos : b.amount c ≤ 0 := by
      unfold Batch.amount
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos leak start)
        (by split <;> first | exact signal | exact le_rfl)
    rw [predict] at found
    split at found
    · refine ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) ?_ found
      unfold Batch.carry
      split <;> first | exact nonpos | exact le_rfl
    · rename_i diff
      rw [(b.inhibiting nonpos diff).1] at found
      simpa using (Prod.mk.inj (Option.some.inj found)).2.symm

/-- Two integrations with half the initial contribution remaining at
the second. The contact itself has no arrival at that second time. -/
def sample (t : ℕ) (a x : ℝ) : Batch :=
  ⟨t, 1/2, 0, x, a, false, 1, 0⟩

theorem delayed_example :
    let plus := sample 1 0.4 0
    let minus := sample 1 (-0.4) 0
    let low := sample 2 0 0.9
    let high := sample 2 0 1.1
    compareCells [plus,low] 0 0 = some (2,-1) ∧
    compareCells [minus,high] 0 0 = some (2,1) ∧
    predict [low] 0.4 0 = none ∧ predict [high] (-0.4) 0 = none := by
  norm_num [sample, compareCells, predict, Batch.pre, Batch.post, Batch.fires,
    Batch.amount, Batch.carry]

end
end Research.PassiveContribution
