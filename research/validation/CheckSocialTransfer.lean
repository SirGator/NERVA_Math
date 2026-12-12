import Research.Model.PairedMotor

/-!
A communication-only learning phase followed by blind transfer.

The host projects the learner's motor history onto a public transcript.
Only the rendered screen reaches the learner. Messages, hidden partner
state and scores are never additional inputs. A partner can depend on
the entire public transcript and its own fixed random tape. Timing and
observable side effects must be matched too. If a partner changes a file
or the test GUI by another route, this model does not apply.

All forks start from a common full checkpoint, including RNG and feedback.
At transfer the guest is reset to the same unseen task and the partner is
absent. No assumption that the retained state represents acquired knowledge.
-/
namespace Research.SocialTransfer
open PairedMotor

variable {S K V Public Msg : Type}

structure Room (K V Public Msg : Type) where
  publish : List K → Public
  screen : List K → Option Msg → V

abbrev Partner (Public Msg : Type) := Nat → Public → Option Msg

def free : Partner Public Msg := fun _ _ => none
def fixed (tape : Nat → Option Msg) : Partner Public Msg := fun t _ => tape t
def mixed (cut : Nat) (live : Partner Public Msg) : Partner Public Msg :=
  fun i transcript => if i < cut then live i transcript else none

variable (room : Room K V Public Msg) (step : S → V → S × K) (start : S)
    (live other : Partner Public Msg)

def display (xs : List K) := room.screen xs (live xs.length (room.publish xs))

def train (n : Nat) := run step (display room live) start n

/-- Only the complete learner checkpoint survives. Blind trials have a
separate test transition (e.g. frozen plasticity) and no partner argument. -/
def blind (test : S → V → S × K) (guest : World V K) (checkpoint : S) (n : Nat) :=
  (run test guest checkpoint n).2

/-- Fresh disconnected room. Its display ignores all partner responses,
including those that could have differed on unvisited action histories. -/
theorem unplugged (n : Nat) :
    train room step start (mixed 0 live) n = train room step start free n := by
  have off : mixed 0 live = free := by funext i xs; simp [mixed, free]
  rw [off]

/-- For a fixed learner checkpoint, the disconnected path agrees with
the blind execution that does not invoke any partner or transcript callback. -/
theorem blind_disconnected (k : Nat) :
    (train room step start (mixed 0 live) k).2 =
      blind step (fun xs => room.screen xs none) start k := by
  rw [unplugged]
  rfl

/-- Matched visible histories force identical learner states and physical
outputs by closed-loop coupling, even for different partner algorithms. -/
theorem equal_screens (n : Nat)
    (same : ∀ i < n, display room live (train room step start live i).2 =
      display room other (train room step start other i).2) :
    train room step start live n = train room step start other n :=
  indistinguishable step _ _ start n same

/-- A difference on a blind test requires both a checkpoint difference
and a visible difference during training at a common motor prefix. -/
theorem transfer_witness (n k : Nat) (test : S → V → S × K) (guest : World V K)
    (diff : blind test guest (train room step start live n).1 k ≠
      blind test guest (train room step start other n).1 k) :
    (train room step start live n).1 ≠ (train room step start other n).1 ∧
    ∃ i < n, train room step start live i = train room step start other i ∧
      display room live (train room step start live i).2 ≠
        display room other (train room step start live i).2 := by
  have state : (train room step start live n).1 ≠ (train room step start other n).1 :=
    fun h => diff (congrArg (fun s => blind test guest s k) h)
  exact ⟨state, Grounding.prefix_witness step start (display room live) (display room other)
    n (fun h => state (congrArg Prod.fst h))⟩

/-- The interactive-first arm changes the partner schedule only after cut.
If its blind result changes, a discriminating frame occurred at or after cut. -/
theorem mixed_witness (cut n k : Nat) (test : S → V → S × K) (guest : World V K)
    (diff : blind test guest (train room step start live n).1 k ≠
      blind test guest (train room step start (mixed cut live) n).1 k) :
    ∃ i < n, cut ≤ i ∧ train room step start live i = train room step start (mixed cut live) i ∧
      display room live (train room step start live i).2 ≠
        display room free (train room step start live i).2 := by
  obtain ⟨_, i, hi, same, contrast⟩ :=
    transfer_witness room step start live (mixed cut live) n k test guest diff
  have len : (train room step start live i).2.length = i :=
    trace_length step (display room live) start i
  by_cases before : i < cut
  · exact (contrast (by simp [display, mixed, len, before])).elim
  · exact ⟨i, hi, Nat.le_of_not_gt before, same, by
      simpa [display, mixed, free, len, before] using contrast⟩

/-- A yoked replay ignores the learner. Its tape records the actual live
responses including silent windows. It need not agree off the realized path. -/
def recorded (i : Nat) := live i (room.publish (train room step start live i).2)

theorem replay_equivalent (n : Nat) :
    train room step start live n =
      train room step start (fixed (recorded room step start live)) n := by
  by_contra differs
  obtain ⟨i, _, _, contrast⟩ := Grounding.prefix_witness step start (display room live)
    (display room (fixed (recorded room step start live))) n differs
  apply contrast
  have len : (train room step start live i).2.length = i :=
    trace_length step (display room live) start i
  change display room live (train room step start live i).2 =
    display room (fixed (recorded room step start live)) (train room step start live i).2
  simp only [display, len, fixed, recorded]

theorem replay_blind (n k : Nat) (test : S → V → S × K) (guest : World V K) :
    blind test guest (train room step start live n).1 k =
      blind test guest (train room step start (fixed (recorded room step start live)) n).1 k :=
  congrArg (fun r : S × List K => blind test guest r.1 k)
    (replay_equivalent room step start live n)

-- F free, S static reference, I interactive, M interactive then free.
-- Matched scores must have the same unit, tasks, denominator and horizon.
-- These are paired contrasts. There is no crossed factorial design.
theorem contrasts (F S I M : Int) :
    I - F = (I - S) + (S - F) ∧
    M - F = (M - I) + (I - S) + (S - F) ∧
    M - S = (M - I) + (I - S) := by omega

namespace Control
-- A one-bit recorder stores the last display and emits the preceding bit.
-- The first answer on a fresh task is independent of that task's display.
def remember (s : Bool) (x : Option Bool) := (x.getD s, s)
def toy : Room Bool (Option Bool) (List Bool) Bool := ⟨id, fun _ msg => msg⟩
def reference : Partner (List Bool) Bool := fixed (fun _ => some false)
def dialogue : Partner (List Bool) Bool := fun _ xs => some (!xs.contains true)
def response (arm : Partner (List Bool) Bool) (task : Bool) :=
  blind remember (fun _ => some task) (train toy remember false arm 2).1 1

/-- A genuinely contingent partner can beat a static reference on one
held-out task purely by the last bit retained. The other task reverses the
comparison. No inference of understanding or benefit of contingency follows. -/
example : dialogue 1 [false] ≠ dialogue 1 [true] ∧
    response dialogue true = [true] ∧ response reference true = [false] ∧
    response dialogue false = [true] ∧ response reference false = [false] ∧
    response (mixed 1 dialogue) false = [true] ∧ response free false = [false] := by
  decide

end Control
end Research.SocialTransfer
