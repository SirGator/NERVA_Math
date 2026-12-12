import Research.Model.Grounding

/-!
Paired tests for tasks supplied only in a guest text file. The recorder may
judge every physical trace after the fact. The controller receives only the
effective sensory stream. A frozen start includes the coupled random state,
motor echo and memory. Learning may continue inside either arm.

This is conditional mathematics. Filenames, icon previews, time, editor
geometry, prior demonstrations and other cues may invalidate the hypotheses.
-/
namespace Research.FileDisclosure
open Grounding

/-- All flags and acceptance tests are external audits. Only `sense` is used
by the controller. `opened` records a successful autonomous opening by the end
of the given prefix, including openings followed by closing the file. -/
structure Arm (Key View : Type) where
  sense : List Key → View
  visible : List Key → Bool
  opened : List Key → Bool
  accepts : List Key → Bool

structure Pair (S Key View : Type) where
  start : S
  horizon : Nat
  a : Arm Key View
  b : Arm Key View

variable {S K V : Type} (step : S → V → S × K) (p : Pair S K V)

def trace (arm : Arm K V) (i : Nat) := (dialogue step p.start arm.sense i).2
def hit (arm : Arm K V) := arm.accepts (trace step p arm p.horizon)
def opened (arm : Arm K V) := arm.opened (trace step p arm p.horizon)

/-- Even if different guest states can respond differently to the same trace,
an identical trace must not be a valid answer in both tasks. -/
def Exclusive := ∀ xs, p.a.accepts xs = true → p.b.accepts xs = false

/-- Before task disclosure the matched worlds must be effectively identical.
Both images must actually contain the task at a distinguishing common prefix.
This condition excludes size-dependent cues even if nobody opened the file. -/
def OnlyFile := ∀ i < p.horizon, ∀ xs,
    trace step p p.a i = xs → trace step p p.b i = xs →
    p.a.sense xs ≠ p.b.sense xs →
    p.a.visible xs = true ∧ p.b.visible xs = true

/-- For the closed-file arm, any actual display of the assignment in the
window must be preceded by an autonomous opening. Excludes preview leaks and
externally pre-opened development trials. -/
def Closed := ∀ arm ∈ [p.a, p.b],
    arm.visible [] = false ∧ arm.opened [] = false ∧
    ∀ i < p.horizon, arm.visible (trace step p arm i) = true →
      arm.opened (trace step p arm i) = true ∧ opened step p arm = true

/-- Identical effective screen histories force a common physical trace. -/
theorem matched (same : ∀ i < p.horizon,
    p.a.sense (trace step p p.a i) = p.b.sense (trace step p p.b i)) :
    trace step p p.a p.horizon = trace step p p.b p.horizon := by
  by_contra diff
  obtain ⟨i, hi, eq, ne⟩ := prefix_witness step p.start p.a.sense p.b.sense p.horizon
    (fun h => diff (congrArg Prod.snd h))
  have e : trace step p p.a i = trace step p p.b i := congrArg Prod.snd eq
  exact ne ((same i hi).trans (congrArg p.b.sense e.symm))

variable [DecidableEq K] [DecidableEq V]

/-- Count a pair once, strictly before a decision. A final frame after the
last physical event, or a displayed but sensor-aliased file, cannot count. -/
def disclosed := (List.range p.horizon).any fun i =>
  let xs := trace step p p.a i
  decide (xs = trace step p p.b i) && p.a.visible xs && p.b.visible xs &&
    decide (p.a.sense xs ≠ p.b.sense xs)

theorem double_hit (exclusive : Exclusive p) (only : OnlyFile step p)
    (a : hit step p p.a = true) (b : hit step p p.b = true) :
    disclosed step p = true := by
  have diff : trace step p p.a p.horizon ≠ trace step p p.b p.horizon := by
    intro eq
    unfold hit at a b
    rw [eq] at a
    exact Bool.false_ne_true ((exclusive _ a).symm.trans b)
  obtain ⟨i, hi, eq, ne⟩ := prefix_witness step p.start p.a.sense p.b.sense p.horizon
    (fun h => diff (congrArg Prod.snd h))
  have e : trace step p p.a i = trace step p p.b i := congrArg Prod.snd eq
  obtain ⟨va, vb⟩ := only i hi _ rfl e.symm ne
  simp only [disclosed, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨i, hi, ⟨⟨⟨e, va⟩, vb⟩, ne⟩⟩

theorem disclosure_needs_opening (closed : Closed step p) (d : disclosed step p = true) :
    opened step p p.a = true ∧ opened step p p.b = true := by
  simp only [disclosed, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at d
  obtain ⟨i, hi, ⟨⟨⟨same, va⟩, vb⟩, _⟩⟩ := d
  exact ⟨((closed p.a (by simp)).2.2 i hi va).2, ((closed p.b (by simp)).2.2 i hi (same ▸ vb)).2⟩

variable (trials : List (Pair S K V))

/-- The two members of each pair get equal weight. -/
def countBoth (flag : Pair S K V → Arm K V → Bool) :=
  trials.countP (fun q => flag q q.a) + trials.countP (fun q => flag q q.b)

/-- The loose outcome score allows blind guesses. For N pairs and D
effective visual disclosures, H ≤ N + D. Valid for either start condition. -/
theorem outcome_bound (valid : ∀ q ∈ trials, Exclusive q ∧ OnlyFile step q) :
    countBoth trials (hit step) ≤ trials.length + trials.countP (fun q => disclosed step q) := by
  unfold countBoth
  induction trials with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨ex, file⟩ := valid q (by simp)
    specialize ih fun x hx => valid x (by simp [hx])
    have joint := double_hit step q ex file
    simp only [List.countP_cons, List.length_cons]
    split <;> split <;> split <;> first | omega | grind

/-- If O of the 2N individual arms opened the file, D ≤ O/2.
Hence 2H ≤ 2N + O. A low opening rate constrains even a perfect reader. -/
theorem opening_bound (valid : ∀ q ∈ trials, Exclusive q ∧ OnlyFile step q ∧ Closed step q) :
    2 * countBoth trials (hit step) ≤ 2 * trials.length + countBoth trials (opened step) := by
  have h := outcome_bound step trials fun q hq => ⟨(valid q hq).1, (valid q hq).2.1⟩
  have ha := List.countP_mono_left (l := trials) (p := fun q => disclosed step q)
    (q := fun q => opened step q q.a)
    fun q hq d => (disclosure_needs_opening step q (valid q hq).2.2 d).1
  have hb := List.countP_mono_left (l := trials) (p := fun q => disclosed step q)
    (q := fun q => opened step q q.b)
    fun q hq d => (disclosure_needs_opening step q (valid q hq).2.2 d).2
  unfold countBoth at *
  omega

omit [DecidableEq K] [DecidableEq V] in
/-- Full validation requires autonomous opening. Additional requirements
such as correct output and independent visual reading can only lower this count. -/
theorem strict_bound (passes : Pair S K V → Arm K V → Bool)
    (requiresOpen : ∀ q ∈ trials, ∀ arm ∈ [q.a, q.b],
      passes q arm = true → opened step q arm = true) :
    countBoth trials passes ≤ countBoth trials (opened step) :=
  Nat.add_le_add (List.countP_mono_left fun q hq => requiresOpen q hq q.a (by simp))
    (List.countP_mono_left fun q hq => requiresOpen q hq q.b (by simp))

/-- An opening rate at most 10% gives at most 55% loose outcomes and 10%
full validations. Integer arithmetic avoids rounding or a nonempty-sample premise. -/
theorem low_opening_rate (valid : ∀ q ∈ trials, Exclusive q ∧ OnlyFile step q ∧ Closed step q)
    (passes : Pair S K V → Arm K V → Bool)
    (requiresOpen : ∀ q ∈ trials, ∀ arm ∈ [q.a, q.b],
      passes q arm = true → opened step q arm = true)
    (low : 10 * countBoth trials (opened step) ≤ 2 * trials.length) :
    100 * countBoth trials (hit step) ≤ 55 * (2 * trials.length) ∧
    100 * countBoth trials passes ≤ 10 * (2 * trials.length) := by
  have loose := opening_bound step trials valid
  have strict := strict_bound step trials passes requiresOpen
  omega

namespace Control
-- A one-bit external test display, not a task implementation.
def echo (_ : Unit) (x : Bool) := ((), x)
def arm (target cue visible : Bool) : Arm Bool Bool :=
  ⟨fun _ => cue, fun _ => visible, fun _ => false, fun xs => decide (xs = [target])⟩
def test (cue visible : Bool) : Pair Unit Bool Bool :=
  ⟨(), 1, arm false false visible, arm true cue visible⟩

theorem exclusive (cue visible : Bool) : Exclusive (test cue visible) := by
  intro xs h
  simp [test, arm] at h
  simp [test, arm, h]

-- Both tasks remain hidden. Exactly one of the two guesses is right.
example : countBoth [test false false] (hit echo) = 1 ∧
    disclosed echo (test false false) = false := by decide

-- A different icon or any other cue outside the file invalidates OnlyFile.
-- Two superficially successful outcomes with no opening or disclosure.
example : countBoth [test true false] (hit echo) = 2 ∧
    countBoth [test true false] (opened echo) = 0 ∧
    disclosed echo (test true false) = false := by decide

example : ¬ OnlyFile echo (test true false) := by
  intro only
  exact Bool.false_ne_true (only 0 (by decide) [] rfl rfl (by decide)).1

-- The task is already visible at t=0 (external opening or preview).
-- A genuine visual distinction here supplies no autonomous navigation evidence.
example : countBoth [test true true] (hit echo) = 2 ∧
    countBoth [test true true] (opened echo) = 0 ∧
    disclosed echo (test true true) = true := by decide

example : ¬ Closed echo (test true true) := by
  intro closed
  exact Bool.false_ne_true (closed _ List.mem_cons_self).1.symm

-- Displaying the file does not ensure the effective sensor distinguishes it.
example : countBoth [test false true] (hit echo) = 1 ∧
    disclosed echo (test false true) = false := by decide
-- A common physical event exposes the target on the next observation.
-- The distinction can be used only if another decision remains.
def afterEvent (target : Bool) : Arm Bool Bool where
  sense xs := !xs.isEmpty && target
  visible xs := !xs.isEmpty
  opened xs := !xs.isEmpty
  accepts xs := decide (xs = [false, target])

def second (n : Nat) : Pair Unit Bool Bool := ⟨(), n, afterEvent false, afterEvent true⟩

example : Exclusive (second 2) ∧ OnlyFile echo (second 2) ∧ Closed echo (second 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro xs h
    simp [second, afterEvent] at h
    simp [second, afterEvent, h]
  · intro i hi xs _ _ diff
    cases xs with
    | nil => exact (diff rfl).elim
    | cons => exact ⟨rfl, rfl⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨rfl, rfl, fun _ _ seen => ⟨seen, by decide⟩⟩

example : countBoth [second 1] (opened echo) = 2 ∧ disclosed echo (second 1) = false ∧
    countBoth [second 2] (hit echo) = 2 ∧ disclosed echo (second 2) = true := by decide

end Control

end Research.FileDisclosure
