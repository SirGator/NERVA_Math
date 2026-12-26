import Token.Execution.SequenceReplay
import Token.Memory.SynapticTrace

/-!
# H82 · Local write timing

One detector per source, sampled after each internal transition. Its last
activity is used to measure motion. Its last released activity is the
presynaptic reference for the next write. No token clock enters the rule.
-/

namespace NERVA.Token.LocalWrite

noncomputable section

structure Config where
  ρ : ℝ
  ε : ℝ
  α : ℝ
  retention : ρ ∈ Set.Ioc (0 : ℝ) 1
  threshold : 0 < ε
  fraction : α ∈ Set.Ioo (0 : ℝ) 1

structure State where
  previous : ℝ
  peak : ℝ
  armed : Bool
  reference : ℝ

def start (h : ℝ) : State := ⟨h, 0, false, h⟩

variable (c : Config) (s : State) (x : ℝ)

def motion (s : State) (x : ℝ) := |x - s.previous|

def peak := max (motion s x) (c.ρ * s.peak)

def release : Bool :=
  s.armed && decide (motion s x ≤ c.α * peak c s x)

def step : State :=
  { previous := x
    peak := peak c s x
    armed := if release c s x then false else
      s.armed || decide (c.ε < motion s x ∧ motion s x = peak c s x)
    reference := if release c s x then x else s.reference }

theorem release_iff :
    release c s x = true ↔ s.armed = true ∧ motion s x ≤ c.α * peak c s x := by
  simp [release]

/-- A pause releases exactly the sources already armed. -/
theorem release_at_rest : release c s s.previous = s.armed := by
  have h : 0 ≤ c.α * max 0 (c.ρ * s.peak) := mul_nonneg c.fraction.1.le (le_max_left ..)
  simp [release, peak, motion, h]

/-- A sufficiently large new peak arms the source. A pause immediately
after it releases the write, even if the source was previously disarmed. -/
theorem peak_then_pause (large : c.ε < motion s x) (high : c.ρ * s.peak ≤ motion s x) :
    release c s x = false ∧ release c (step c s x) x = true := by
  have hp : peak c s x = motion s x := max_eq_left high
  have small := mul_lt_of_lt_one_left (c.threshold.trans large) c.fraction.2
  have off : release c s x = false := by simp [release, hp, not_le.mpr small]
  refine ⟨off, ?_⟩
  change release c (step c s x) (step c s x).previous = true
  rw [release_at_rest]
  simp [step, off, large, hp]

theorem no_adjacent (fire : release c s x = true) (next : ℝ) :
    release c (step c s x) next = false := by
  have disarmed : (step c s x).armed = false := by simp [step, fire]
  simp [release, disarmed]

/-- A residual peak can prevent rearming even above the absolute threshold. -/
theorem blocked (off : s.armed = false)
    (small : motion s x ≤ c.ε ∨ motion s x < c.ρ * s.peak) :
    release c s x = false ∧ (step c s x).armed = false := by
  have skip : ¬ (c.ε < motion s x ∧ motion s x = peak c s x) := by
    rintro ⟨large, high⟩
    rcases small with le | lt
    · exact (not_lt.mpr le) large
    · exact (ne_of_lt (lt_of_lt_of_le lt (le_max_right ..))) high
  simp [step, release, off, skip]

def changes (previous : ℝ) : List ℝ → List ℝ
  | [] => []
  | h :: hs => |h - previous| :: changes h hs

def flags (xs : List ℝ) : List Bool :=
  (SequenceReplay.record (fun t h => (step c t h, release c t h)) s xs).2

/-- Equal absolute changes imply identical release timing, even for
different signs, baselines and references. Write values can still differ. -/
theorem same_timing (t : State) (xs ys : List ℝ)
    (ha : s.armed = t.armed) (hp : s.peak = t.peak)
    (he : changes s.previous xs = changes t.previous ys) :
    flags c s xs = flags c t ys := by
  induction xs generalizing s t ys with
  | nil => cases ys <;> simp [changes, flags, SequenceReplay.record] at he ⊢
  | cons a xs ih =>
    cases ys with
    | nil => simp [changes] at he
    | cons b ys =>
      simp only [changes, List.cons.injEq] at he
      have hm : motion s a = motion t b := he.1
      have pk : peak c s a = peak c t b := by simp [peak, hm, hp]
      have hf : release c s a = release c t b := by simp [release, ha, hm, pk]
      change release c s a :: flags c (step c s a) xs = release c t b :: flags c (step c t b) ys
      rw [hf, ih (step c s a) (step c t b) ys ?_ pk he.2]
      simp [step, hf, ha, pk, hm]

def count (xs : List ℝ) : ℕ := (flags c s xs).count true

theorem count_cons (xs : List ℝ) :
    count c s (x :: xs) = (release c s x).toNat + count c (step c s x) xs := by
  cases h : release c s x <;> simp [count, flags, SequenceReplay.record, h, add_comm]

/-- A nonempty quiet interval produces exactly one release if armed, else none. -/
theorem quiet (n : ℕ) :
    count c s (List.replicate (n+1) s.previous) = s.armed.toNat := by
  induction n generalizing s with
  | zero =>
    rw [List.replicate_succ, count_cons, release_at_rest]
    simp [count, flags, SequenceReplay.record]
  | succ n ih =>
    rw [List.replicate_succ, count_cons, release_at_rest, show
      count c (step c s s.previous) (List.replicate (n+1) s.previous) =
        (step c s s.previous).armed.toNat from ih _]
    cases h : s.armed <;> simp [step, release_at_rest, h, motion, not_lt.mpr c.threshold.le]

/-- A release uses one tick and consumes an armed state. The remaining
credit allows this bound to compose across arbitrary cuts. -/
theorem budget (xs : List ℝ) :
    2 * count c s xs + (xs.foldl (step c) s).armed.toNat ≤ xs.length + s.armed.toNat := by
  induction xs generalizing s with
  | nil => simp [count, flags, SequenceReplay.record]
  | cons h hs ih =>
    have one : 2 * (release c s h).toNat + (step c s h).armed.toNat ≤ 1 + s.armed.toNat := by
      cases fire : release c s h with
      | true => simp [step, fire, ((release_iff c s h).mp fire).1]
      | false => cases (step c s h).armed <;> simp
    rw [count_cons, List.length_cons, List.foldl_cons]
    specialize ih (step c s h)
    omega

theorem initial_bound (h : ℝ) (xs : List ℝ) :
    count c (start h) xs ≤ xs.length / 2 := by
  have b := budget c (start h) xs
  simp only [start, Bool.toNat_false] at b ⊢
  omega

/-- One outgoing edge of this source. The gate can depend on the edge
and its target. The current reference is read before replacing it. -/
def write (trace gate post polarity : ℝ) : ℝ :=
  if release c s x then synapticTraceStep 1 trace gate s.reference post polarity else trace

theorem keep (off : release c s x = false) (trace gate post polarity : ℝ) :
    write c s x trace gate post polarity = trace ∧ (step c s x).reference = s.reference := by
  simp [write, step, off]

theorem commit (fire : release c s x = true) (trace gate post polarity : ℝ) :
    write c s x trace gate post polarity = synapticTraceStep 1 trace gate s.reference post polarity ∧
      (step c s x).reference = x := by
  simp [write, step, fire]

theorem write_bounds (trace gate post polarity : ℝ) (hs : trace ∈ Set.Icc (-(9/10)) (9/10)) :
    write c s x trace gate post polarity ∈ Set.Icc (-(9/10)) (9/10) := by
  unfold write
  split
  · exact synapticTraceStep_bounds ..
  · exact hs

/-- This includes the first release after a zero start. The reference
may advance even when the edge value stays unchanged. -/
theorem zero_drive (trace gate post polarity : ℝ) (hs : trace ∈ Set.Icc (-(9/10)) (9/10))
    (zero : gate = 0 ∨ s.reference = 0) : write c s x trace gate post polarity = trace := by
  unfold write
  split
  · have closed := synapticTraceStep_closed 1 trace s.reference post polarity (by norm_num) hs
    rcases zero with hg | hr
    · simpa [hg] using closed
    · simpa [synapticTraceStep, hr] using closed
  · rfl

end
end NERVA.Token.LocalWrite
