module

public import Research.LocalDynamics.ParallelProgram

@[expose] public section

/-! E-40. Online consolidation, reversible transmission and local validation
of an upstream prediction. Time in these bounds counts accepted observations.
The sensor interface represents a unique observation by `some` and an absent
or ambiguous one by `none`. -/
namespace Research.LocalDynamics.Continual

open ParallelProgram (Reading strengthQ)

structure Contact where
  z : ℤ
  streak : ℤ
  enabled : Bool
  deriving DecidableEq, Repr

def Valid (s : Contact) : Prop :=
  ParallelProgram.valid s.z ∧ -2 ≤ s.streak ∧ s.streak ≤ 2 ∧
    (1 ≤ s.z → s.enabled = true)

/-- Potential to elicit a spike at unit threshold in isolation. -/
def fires (s : Contact) : Prop := s.enabled = true ∧ 4 ≤ strengthQ s.z

theorem fires_iff {s : Contact} (h : Valid s) : fires s ↔ 1 ≤ s.z := by
  rw [fires, ParallelProgram.threshold]
  exact ⟨And.right, fun hz => ⟨h.2.2.2 hz, hz⟩⟩

/-- Only consecutive *directed* samples confirm an update. A disabled
contact still receives traces and may recover its transmission. -/
def update (s : Contact) : Reading → Contact
  | .own =>
    if 0 < s.streak then
      let z := ParallelProgram.step s.z .own
      ⟨z, 2, s.enabled || decide (1 ≤ z)⟩
    else {s with streak := 1}
  | .opponent =>
    if s.streak < 0 then
      let z := ParallelProgram.step s.z .opponent
      ⟨z, -2, decide (1 ≤ z)⟩
    else {s with streak := -1}
  | _ => s

theorem valid_update {s : Contact} (h : Valid s) (r : Reading) : Valid (update s r) := by
  cases r
  · by_cases hr : 0 < s.streak
    · simp [Valid, update, hr, ParallelProgram.step_valid Reading.own h.1]
      exact Or.inr
    · simpa [Valid, update, hr, h.1] using h.2.2.2
  · by_cases hr : s.streak < 0
    · simp [Valid, update, hr, ParallelProgram.step_valid Reading.opponent h.1]
    · simpa [Valid, update, hr, h.1] using h.2.2.2
  all_goals exact h

theorem stable {s : Contact} (h : Valid s) (stream : List Reading) :
    Valid (stream.foldl update s) := by
  induction stream generalizing s with
  | nil => exact h
  | cons r _ ih => exact ih (valid_update h r)

def directed : Reading → Bool
  | .own | .opponent => true
  | _ => false

/-- Deleting all missing, unavailable and ambiguous samples preserves
the entire contact, including the streak across an interruption. -/
theorem skip_neutral (stream : List Reading) (s : Contact) :
    stream.foldl update s = (stream.filter directed).foldl update s := by
  induction stream generalizing s with
  | nil => rfl
  | cons r tail ih =>
    rw [List.foldl_cons, ih]
    cases r <;> rfl

theorem one_outlier {s : Contact} (committed : 0 < s.streak) :
    update s .opponent = {s with streak := -1} := by
  simp [update, not_lt.mpr committed.le]

private theorem confirmed_run (n : ℕ) {s : Contact} (h : Valid s) (hot : 0 < s.streak) :
    ((List.replicate n Reading.own).foldl update s).z = min 4 (s.z + n) := by
  induction n generalizing s with
  | zero => simp [min_eq_right h.1.2]
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih (valid_update h .own) (by simp [update, hot])]
    simp only [update, hot, ↓reduceIte, ParallelProgram.step, Nat.cast_succ]
    omega

theorem six_recover {s : Contact} (h : Valid s) (stream : List Reading)
    {n : ℕ} (enough : 6 ≤ n) (positive : stream.filter directed = List.replicate n .own) :
    fires (stream.foldl update s) := by
  rw [fires_iff (stable h stream), skip_neutral, positive]
  cases n with
  | zero => contradiction
  | succ n =>
    have h₁ := valid_update h .own
    have lower := h₁.1.1
    have hot : 0 < (update s .own).streak := by
      by_cases hs : 0 < s.streak <;> simp [update, hs]
    rw [List.replicate_succ, List.foldl_cons, confirmed_run n h₁ hot]
    omega

private theorem rejected_run (n : ℕ) {s : Contact} (h : Valid s) (cold : s.streak < 0) :
    ((List.replicate n Reading.opponent).foldl update s).z = max (-4) (s.z - n) := by
  induction n generalizing s with
  | zero => simp [max_eq_right h.1.1]
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih (valid_update h .opponent) (by simp [update, cold])]
    simp only [update, cold, ↓reduceIte, ParallelProgram.step, Nat.cast_succ]
    omega

theorem five_silence {s : Contact} (h : Valid s) {n : ℕ} (enough : 5 ≤ n) :
    ¬ fires ((List.replicate n Reading.opponent).foldl update s) := by
  rw [fires_iff (stable h _)]
  cases n with
  | zero => contradiction
  | succ n =>
    have h₁ := valid_update h .opponent
    have upper := h₁.1.2
    have cold : (update s .opponent).streak < 0 := by
      by_cases hs : s.streak < 0 <;> simp [update, hs]
    rw [List.replicate_succ, List.foldl_cons, rejected_run n h₁ cold]
    omega

/-- A well-established contact deactivates at zero. From the opposite
extreme five confirmations are still insufficient. -/
theorem shutdown_and_revival :
    (List.replicate 5 Reading.opponent).foldl update ⟨4, 2, true⟩ = ⟨0, -2, false⟩ ∧
    (List.replicate 5 Reading.own).foldl update ⟨-4, -2, false⟩ = ⟨0, 2, false⟩ ∧
    (List.replicate 6 Reading.own).foldl update ⟨-4, -2, false⟩ = ⟨1, 2, true⟩ := by
  decide

section Receiver

variable {X Y : Type}

structure Feedback (X Y : Type) where
  early : Option X
  late : Option X
  target : Option Y

variable [DecidableEq X] [DecidableEq Y]

def accept (x : X) (f : Feedback X Y) : Option Y :=
  if f.early = some x ∧ f.late = some x then f.target else none

def assess (y : Y) (target : Y) : Reading := if target = y then .own else .opponent

abbrev Region (X Y : Type) := X → Y → Contact

def receive (w : Region X Y) (f : Feedback X Y) : Region X Y :=
  fun x y => match accept x f with
    | none => w x y
    | some t => update (w x y) (assess y t)

/-- Events for other contexts and rejected events disappear from the
local history. The upstream predictions may depend on all prior events. -/
theorem local_history (w : Region X Y) (stream : List (Feedback X Y)) (x : X) (y : Y) :
    stream.foldl receive w x y =
    ((stream.filterMap (accept x)).map (assess y)).foldl update (w x y) := by
  induction stream generalizing w with
  | nil => rfl
  | cons f tail ih =>
    rw [List.foldl_cons, ih]
    cases h : accept x f <;> simp [receive, h]

/-- Starting with arbitrary valid contacts, six matching reports for
this context suffice for a unique active output. Other contexts can
change and reports can be rejected between those six observations. -/
theorem relearn {w : Region X Y} {x : X} {t : Y} (valid : ∀ y, Valid (w x y))
    (stream : List (Feedback X Y)) {n : ℕ} (enough : 6 ≤ n)
    (reports : stream.filterMap (accept x) = List.replicate n t) (y : Y) :
    fires (stream.foldl receive w x y) ↔ t = y := by
  rw [local_history, reports, List.map_replicate]
  by_cases eq : t = y
  · rw [assess, ite_eq_left eq]
    refine iff_of_true (six_recover (valid y) _ enough ?_) eq
    simp [directed]
  · rw [assess, ite_eq_right eq]
    exact iff_of_false (five_silence (valid y) (by omega)) eq

def Trustworthy (g : X → Y) (f : Feedback X Y) : Prop :=
  ∀ x t, f.late = some x → f.target = some t → t = g x

def Correct (g : X → Y) (w : Region X Y) : Prop :=
  ∀ x y, Valid (w x y) ∧ (fires (w x y) ↔ g x = y)

theorem preserve_step {g : X → Y} {w : Region X Y} {f : Feedback X Y}
    (ok : Correct g w) (trusted : Trustworthy g f) : Correct g (receive w f) := by
  intro x y
  obtain ⟨hv, hs⟩ := ok x y
  rw [fires_iff hv] at hs
  unfold receive
  cases ht : accept x f with
  | none => exact ok x y
  | some t =>
    have eq : t = g x := by
      unfold accept at ht
      split at ht
      · next agreed => exact trusted x t agreed.2 ht
      · contradiction
    subst t
    refine ⟨valid_update hv _, ?_⟩
    rw [fires_iff (valid_update hv _)]
    by_cases good : g x = y
    · have pos := hs.mpr good
      simp only [assess, good, ↓reduceIte, update, ParallelProgram.step]
      split <;> simp <;> omega
    · have low := mt hs.mp good
      simp only [assess, good, ↓reduceIte, update, ParallelProgram.step]
      split <;> simp <;> omega

/-- An arbitrary sequence of changes at the sender cannot corrupt an
already correct receiver provided the late reports respect its fixed map.
This is a safety property and does not guarantee that reports arrive. -/
theorem preserve_receiver {g : X → Y} {w : Region X Y} (ok : Correct g w)
    (stream : List (Feedback X Y)) (trusted : ∀ f ∈ stream, Trustworthy g f) :
    Correct g (stream.foldl receive w) := by
  induction stream generalizing w with
  | nil => exact ok
  | cons f tail ih =>
    exact ih (preserve_step ok (trusted f (by simp))) fun r mem =>
      trusted r (List.mem_cons_of_mem _ mem)

end Receiver

/-- An accepted binary trial supplies the attempted action and the sign
of progress. A missing action or missing progress is not a failure. -/
def progressEvidence (copy success y : Bool) : Reading :=
  if (copy == y) = success then .own else .opponent

theorem progress_eq_assess (a target y : Bool) :
    progressEvidence a (a == target) y = assess y target := by
  cases a <;> cases target <;> cases y <;> rfl

/-- For one class the entire update history agrees with the direct
target history in `local_history`, even when the chosen actions vary. -/
theorem progress_history {X : Type} (g : X → Bool) (x : X) (y : Bool)
    (actions : List Bool) (s : Contact) :
    actions.foldl (fun c a => update c (progressEvidence a (a == g x) y)) s =
    ((List.replicate actions.length (g x)).map (assess y)).foldl update s := by
  induction actions generalizing s with
  | nil => rfl
  | cons a tail ih =>
    rw [List.foldl_cons, progress_eq_assess, ih, List.length_cons, List.replicate_succ]
    rfl

/-- A single wrong bit reverses the evidence for every motor candidate. -/
theorem progress_flip (a target y : Bool) :
    progressEvidence (!a) (a == target) y = assess y (!target) ∧
    progressEvidence a (!(a == target)) y = assess y (!target) := by
  cases a <;> cases target <;> cases y <;> decide

namespace Audit

/-! One recognized context, indexed by its own visits. In this real-valued
model r = exp(−Δ/τ). A fully depleted contact with recovery time τ/4 has
recovered the fraction 1 − r⁴ at the next visit. The constant 1/2 is
the residual query drive when a unique motor response inhibits the query. -/

noncomputable def charge (x r : ℝ) : ℝ := r * x + 5 / 32

noncomputable def voltage (initial : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | i + 1 =>
    let v := charge (voltage initial r i) (r i)
    if 1 ≤ v then 0 else v

def query (x r : ℝ) : Prop :=
  1 ≤ 1 / 2 + 5 / 4 * (1 - r ^ 4) ∨ 1 ≤ charge x r

/-- Without the recovering edge the slow cell alone can remain silent
forever, even if the context keeps returning. -/
theorem starvation {r : ℕ → ℝ} (gaps : ∀ i, 0 ≤ r i ∧ r i ≤ 4 / 5) (i : ℕ) :
    charge (voltage 0 r i) (r i) < 1 := by
  have step (k : ℕ) {x : ℝ} (hx : x ≤ 25 / 32) : charge x (r k) ≤ 25 / 32 := by
    unfold charge
    linarith only [mul_le_mul_of_nonneg_left hx (gaps k).1, (gaps k).2]
  have bound : voltage 0 r i ≤ 25 / 32 := by
    induction i with
    | zero => norm_num [voltage]
    | succ k ih =>
      simp only [voltage]
      split
      · norm_num
      · exact step k ih
  exact lt_of_le_of_lt (step i bound) (by norm_num)

theorem quiet_factor {x r : ℝ} (hr : 0 ≤ r) (quiet : ¬ query x r) : 7 / 8 < r := by
  by_contra! h
  apply quiet
  left
  linarith only [pow_le_pow_left₀ hr h 4]

theorem quiet_voltage {r : ℕ → ℝ} {initial : ℝ} (start : 0 ≤ initial)
    (gaps : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (n : ℕ)
    (quiet : ∀ i < n, ¬ query (voltage initial r i) (r i)) :
    5 / 4 * (1 - (7 / 8) ^ n) ≤ voltage initial r n := by
  induction n with
  | zero => simpa [voltage] using start
  | succ n ih =>
    have lower := ih fun i hi => quiet i (Nat.lt_succ_of_lt hi)
    have q := quiet n n.lt_succ_self
    have low := quiet_factor (gaps n).1 q
    have sub : ¬ 1 ≤ charge (voltage initial r n) (r n) := fun h => q (.inr h)
    have pos : 0 ≤ voltage initial r n := by
      linarith only [lower, pow_le_one₀ (show (0 : ℝ) ≤ 7 / 8 by norm_num) (by norm_num) (n := n)]
    simp only [voltage, sub, ↓reduceIte, pow_succ]
    unfold charge
    linarith only [lower, mul_le_mul_of_nonneg_right low.le pos]

/-- At least one query in thirteen recognized visits. This bounds requests
in the ideal recurrence and assumes nothing about delivery of feedback. -/
theorem query_by_thirteen {r : ℕ → ℝ} {initial : ℝ} (start : 0 ≤ initial)
    (gaps : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    ∃ i < 13, query (voltage initial r i) (r i) := by
  by_contra! quiet
  have lower := quiet_voltage start gaps 13 quiet
  have sub : ¬ 1 ≤ charge (voltage initial r 12) (r 12) :=
    fun h => quiet 12 (by decide) (.inr h)
  rw [show 13 = 12 + 1 from rfl, voltage] at lower
  simp only [sub, ↓reduceIte] at lower
  exact sub (le_trans (by norm_num) lower)

end Audit

end Research.LocalDynamics.Continual
