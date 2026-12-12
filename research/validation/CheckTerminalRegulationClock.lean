import Std

/-! H126. Tick 48 is the completed parent state. A segment (s,s+n]
integrates each new tick before any maintenance at that tick. Saving
the absolute tick is distinct from resetting the maintenance anchor. -/
namespace Research.TerminalRegulationClock

def due (anchor tick : Nat) : Bool := decide (anchor < tick ∧ (tick-anchor) % 10 = 0)

def events (anchor s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => events anchor s n ++ (if due anchor (s+n+1) then [s+n+1] else [])

theorem resume (s n m : Nat) :
    events 48 s (n+m) = events 48 s n ++ events 48 (s+n) m := by
  induction m with
  | zero => simp [events]
  | succ m ih => rw [Nat.add_succ, events, events, ih, List.append_assoc, Nat.add_assoc s n m]

theorem count (s n : Nat) (hs : 48 ≤ s) :
    (events 48 s n).length = (s+n-48)/10 - (s-48)/10 := by
  induction n with
  | zero => simp [events]
  | succ n ih =>
    rw [events, List.length_append, ih]
    split <;> simp [due] at * <;> omega

/-- Zero-based window. The residual phase cycles every five windows. -/
def window (w : Nat) := events 48 (48+32*w) 32

theorem phase (w : Nat) :
    (32*w)%10 = 2*(w%5) ∧ (window w).length = if w%5 = 4 then 4 else 3 := by
  unfold window
  rw [count _ _ (by omega)]
  have decomp : 32*w = 10*(3*w+w/5) + 2*(w%5) := by omega
  have rem : 2*(w%5) < 10 := by omega
  have ph : (32*w)%10 = 2*(w%5) := by
    rw [decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt rem]
  rw [show 48+32*w-48 = 32*w by omega]
  split <;> omega

theorem four_windows :
    window 0 = [58,68,78] ∧ window 1 = [88,98,108] ∧
    window 2 = [118,128,138] ∧ window 3 = [148,158,168] ∧
    (events 48 48 (4*32)).length = 12 := by
  rw [count 48 (4*32) (by decide)]
  decide

/-- Same count, wrong ticks. A count-only check misses this error. -/
theorem wrong_restart :
    events 80 80 32 = [90,100,110] ∧
    (events 80 80 32).length = (window 1).length ∧ events 80 80 32 ≠ window 1 := by decide

variable {S : Type} (integrate maintain : Nat → S → S)

def step (tick : Nat) (s : S) : S :=
  let integrated := integrate tick s
  if due 48 tick then maintain tick integrated else integrated

theorem order (s : S) :
    step integrate maintain 57 s = integrate 57 s ∧
    step integrate maintain 58 s = maintain 58 (integrate 58 s) := ⟨rfl,rfl⟩

def run (s : S) (tick : Nat) : Nat → S
  | 0 => s
  | n+1 => step integrate maintain (tick+n+1) (run s tick n)

/-- State includes the complete local history and any random state.
Both functions use the same inputs indexed by absolute tick. -/
theorem restart (s : S) (tick n m : Nat) :
    run integrate maintain s tick (n+m) =
    run integrate maintain (run integrate maintain s tick n) (tick+n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, run, run, ih, Nat.add_assoc tick n m]

end Research.TerminalRegulationClock
