import Std

/-! H115. Paired offline replay of the same captured images after the same
locked preview. The intervention changes only the ON/OFF rate pair in
the first own window. Comparing two different previews does not meet the
shared-history assumption. The model has no direct ablation flag in its
transducer or motor rule. No task label is supplied to either. -/
namespace Research.TerminalPreview

/-- R includes transducer state, pending events and receptor randomness.
B contains all downstream dynamics, decoder state and its randomness.
A wire indexes a delivered input, including its bin within the window.
The brightness raster is always passed unchanged to sense. -/
structure Model where
  Pixel : Type
  Color : Type
  Channel : Type
  Gray : Type
  Rate : Type
  R : Type
  B : Type
  Wire : Type
  Key : Type
  region : Channel → Pixel → Prop
  gray : (Pixel → Color) → Channel → Gray
  localGray : ∀ a b c, (∀ p, region c p → a p = b p) → gray a c = gray b c
  zero : Rate
  change : Gray → Gray → Rate
  still : ∀ x, change x x = zero
  sense : R → (Channel → Gray) → (Channel → Rate) → R × (Wire → Nat)
  act : B → Option Key → (Wire → Nat) → B × Option Key

variable (m : Model)

abbrev Frames := Nat → m.Pixel → m.Color

/-- Frame 0 is the locked preview. Frame i+1 is own window i.
The normal encoder is restored unconditionally from own window 1 on. -/
def rates (f : Frames m) (enabled : Bool) : Nat → m.Channel → m.Rate
  | 0 => fun c => if enabled then m.change (m.gray (f 0) c) (m.gray (f 1) c) else m.zero
  | i+1 => fun c => m.change (m.gray (f (i+1)) c) (m.gray (f (i+2)) c)

structure Result where
  receptor : m.R
  delivered : m.Wire → Nat
  decision : m.B × Option m.Key

def step (r : m.R) (b : m.B) (copy : Option m.Key) (gray : m.Channel → m.Gray)
    (motion : m.Channel → m.Rate) : Result m :=
  let s := m.sense r gray motion
  ⟨s.1, s.2, m.act b copy s.2⟩

variable (r : m.R) (b : m.B) (f : Frames m)

/-- r,b are the common states AFTER the locked preview. No hidden choice
from that preview becomes a copy. Subsequent copies are the arm's own. -/
def run (enabled : Bool) : Nat → Result m
  | 0 => step m r b none (m.gray (f 1)) (rates m f enabled 0)
  | i+1 =>
    let s := run enabled i
    step m s.receptor s.decision.1 s.decision.2 (m.gray (f (i+2))) (rates m f enabled (i+1))

def choice (enabled : Bool) (n : Nat) := (run m r b f enabled n).decision.2

theorem same_rates (eq : rates m f true 0 = rates m f false 0) (n : Nat) :
    run m r b f true n = run m r b f false n := by
  induction n with
  | zero => rw [run, run, eq]
  | succ n ih => rw [run, run, ih]; rfl

/-- Repeating the raster means zero change rates, even if the receptor
has a nontrivial residual state. This does not imply zero delivered spikes. -/
theorem repeated (same : m.gray (f 0) = m.gray (f 1)) :
    rates m f true 0 = (fun _ => m.zero) ∧
    ∀ n, run m r b f true n = run m r b f false n := by
  have zero : rates m f true 0 = (fun _ => m.zero) := by
    funext c
    simp [rates, same, m.still]
  exact ⟨zero, same_rates m r b f zero⟩

/-- A changed decision needs at least one changed delivered input by that
window. Matching scalar totals would not establish matching wire histories. -/
theorem route {n : Nat} (diff : choice m r b f true n ≠ choice m r b f false n) :
    ∃ i ≤ n, ∃ w, (run m r b f true i).delivered w ≠ (run m r b f false i).delivered w := by
  apply Classical.byContradiction
  intro absent
  have eq (i : Nat) (hi : i ≤ n) :
      (run m r b f true i).delivered = (run m r b f false i).delivered :=
    funext fun w => Classical.byContradiction fun h => absent ⟨i,hi,w,h⟩
  have same (i : Nat) (hi : i ≤ n) :
      (run m r b f true i).decision = (run m r b f false i).decision := by
    induction i with
    | zero => exact congrArg (m.act b none) (eq 0 hi)
    | succ i ih =>
      change m.act (run m r b f true i).decision.1 (run m r b f true i).decision.2
        (run m r b f true (i+1)).delivered = m.act (run m r b f false i).decision.1
        (run m r b f false i).decision.2 (run m r b f false (i+1)).delivered
      rw [ih (Nat.le_of_succ_le hi), eq (i+1) hi]
  exact diff (congrArg Prod.snd (same n (Nat.le_refl n)))

theorem immediate (diff : choice m r b f true 0 ≠ choice m r b f false 0) :
    ∃ w, (run m r b f true 0).delivered w ≠ (run m r b f false 0).delivered w := by
  obtain ⟨i,hi,h⟩ := route m r b f diff
  exact Nat.eq_zero_of_le_zero hi ▸ h

/-- Every rate actually modified by this ablation needs an image change
in its own spatial footprint. Unchanged channels contribute no rate change. -/
theorem footprint (text : m.Pixel → Prop) (outside : ∀ p, ¬text p → f 0 p = f 1 p)
    (c : m.Channel) (hz : rates m f true 0 c ≠ m.zero) :
    ∃ p, m.region c p ∧ text p ∧ f 0 p ≠ f 1 p := by
  apply Classical.byContradiction
  intro absent
  have same := m.localGray (f 0) (f 1) c fun p hp =>
    Classical.byContradiction fun h =>
      absent ⟨p,hp,Classical.byContradiction (fun out => h (outside p out)),h⟩
  exact hz (by simp [rates, same, m.still])

/-- A nonzero change rate must come from a footprint with a changed pixel
inside the tested region. The outside check compares preview and reveal,
not merely the two copies of the revealed image. No parsing is inferred. -/
theorem source {n : Nat} (text : m.Pixel → Prop)
    (outside : ∀ p, ¬text p → f 0 p = f 1 p)
    (diff : choice m r b f true n ≠ choice m r b f false n) :
    ∃ c, rates m f true 0 c ≠ m.zero ∧
      ∃ p, m.region c p ∧ text p ∧ f 0 p ≠ f 1 p := by
  apply Classical.byContradiction
  intro absent
  have eq : rates m f true 0 = rates m f false 0 := by
    funext c
    by_cases hz : rates m f true 0 c = m.zero
    · exact hz
    exact False.elim (absent ⟨c,hz,footprint m f text outside c hz⟩)
  exact diff (congrArg (fun s => s.decision.2) (same_rates m r b f eq n))

/-- One-bit receptor delay. The receptor stores the change and releases
the preceding bit. The motor reads only that delivered bit. -/
private def lag : Model where
  Pixel := Unit
  Color := Bool
  Channel := Unit
  Gray := Bool
  Rate := Bool
  R := Bool
  B := Unit
  Wire := Unit
  Key := Bool
  region := fun _ _ => True
  gray := fun frame c => frame c
  localGray := fun _ _ c h => h c trivial
  zero := false
  change := fun u v => u != v
  still := by intro x; simp
  sense := fun previous _ motion => (motion (), fun _ => if previous then 1 else 0)
  act := fun _ _ signal => ((), some (decide (signal () = 1)))

private def reveal : Frames lag := fun i _ => decide (0 < i)

/-- Both first deliveries and choices agree. At the second window the
same fresh rates and same previous action coexist with different choices.
Only the receptor retained the difference. No learning is needed. -/
theorem delayed :
    let a := run lag false () reveal true
    let b := run lag false () reveal false
    (a 0).delivered = (b 0).delivered ∧ (a 0).decision = (b 0).decision ∧
    (a 0).receptor ≠ (b 0).receptor ∧
    rates lag reveal true 1 = rates lag reveal false 1 ∧
    (a 1).decision.2 ≠ (b 1).decision.2 :=
  ⟨rfl, rfl, show true ≠ false by decide, rfl, show some true ≠ some false by decide⟩

end Research.TerminalPreview
