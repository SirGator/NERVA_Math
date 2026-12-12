import Std

/-! H110. One 16-slot episode. Slots 0–5 are observation only.
Slot 6 is the first physical choice after the guest is reset. A
checkpoint contains all randomness, clocks and other pending events.
Only the recorded image and the previous *own* tap enter each step.
The two histories must use the same controller within each pair. -/
namespace Research.TerminalContrast

variable {R W S V X K : Type}

structure State (R W S K : Type) where
  receptor : R
  weights : W
  internal : S
  pending : Option K

/-- R includes transducer residuals and receptor state. X is the complete
current sensory input to the core. S includes all other non-weight state,
including motor and decoder history. -/
structure Model (R W S V X K : Type) where
  sense : R → V → R × X
  core : W → S → X → Option K → W × S × Option K

variable (m : Model R W S V X K) (start : State R W S K)

def response (s : State R W S K) (v : V) :=
  m.core s.weights s.internal (m.sense s.receptor v).2 s.pending

def deliver (i : Nat) (proposal : Option K) := if i < 6 then none else proposal

def advance (i : Nat) (s : State R W S K) (v : V) : State R W S K :=
  let r := response m s v
  ⟨(m.sense s.receptor v).1, r.1, r.2.1, deliver i r.2.2⟩

def before (images : Nat → V) : Nat → State R W S K
  | 0 => start
  | i+1 => advance m i (before images i) (images i)

def sent (images : Nat → V) (i : Nat) :=
  deliver i (response m (before m start images i) (images i)).2.2

/-- Slot zero keeps the checkpoint copy. Even a nonempty hidden proposal
cannot become a physical output or an own copy in the six demo slots. -/
theorem gate (images : Nat → V) :
    (before m start images 0).pending = start.pending ∧
    ∀ i < 6, sent m start images i = none ∧ (before m start images (i+1)).pending = none := by
  refine ⟨rfl, ?_⟩
  intro i hi
  simp [before, advance, sent, deliver, hi]

theorem retained (a b : Nat → V) (same : a 6 = b 6)
    (changed : sent m start a 6 ≠ sent m start b 6) :
    before m start a 6 ≠ before m start b 6 ∧ ∃ i < 6, a i ≠ b i := by
  have diff : before m start a 6 ≠ before m start b 6 := by
    intro eq
    exact changed (by rw [sent, sent, eq, same])
  refine ⟨diff, ?_⟩
  apply Classical.byContradiction
  intro absent
  have state (i : Nat) (hi : i ≤ 6) : before m start a i = before m start b i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have frame : a i = b i := Classical.byContradiction fun h => absent ⟨i, hi, h⟩
      rw [before, before, ih (Nat.le_of_succ_le hi), frame]
  exact diff (state 6 (Nat.le_refl 6))

/-- The same probe pixels need not induce the same current sensory spikes.
With equal weights a changed key requires either a downstream state
difference or a receptor difference that actually changes X. -/
theorem routes (a b : Nat → V) (same : a 6 = b 6)
    (changed : sent m start a 6 ≠ sent m start b 6)
    (fixed : (before m start a 6).weights = (before m start b 6).weights) :
    let u := before m start a 6
    let v := before m start b 6
    u.internal ≠ v.internal ∨
      (u.receptor ≠ v.receptor ∧ (m.sense u.receptor (a 6)).2 ≠ (m.sense v.receptor (b 6)).2) := by
  dsimp only
  by_cases core : (before m start a 6).internal = (before m start b 6).internal
  case neg => exact Or.inl core
  right
  have left : (before m start a 6).pending = none := ((gate m start a).2 5 (by decide)).2
  have right : (before m start b 6).pending = none := ((gate m start b).2 5 (by decide)).2
  have signal : (m.sense (before m start a 6).receptor (a 6)).2 ≠
      (m.sense (before m start b 6).receptor (b 6)).2 := by
    intro eq
    exact changed (by unfold sent response; rw [fixed, core, eq, left, right])
  exact ⟨fun eq => signal (by rw [eq, same]), signal⟩

/-- Matching all *effective* sensory inputs in slot 6 rules out a
receptor-only explanation for that choice, conditional on equal weights. -/
theorem downstream (a b : Nat → V) (same : a 6 = b 6)
    (changed : sent m start a 6 ≠ sent m start b 6)
    (fixed : (before m start a 6).weights = (before m start b 6).weights)
    (bins : (m.sense (before m start a 6).receptor (a 6)).2 =
            (m.sense (before m start b 6).receptor (b 6)).2) :
    (before m start a 6).internal ≠ (before m start b 6).internal := by
  rcases routes m start a b same changed fixed with diff | alt
  · exact diff
  · exact False.elim (alt.2 bins)

/-- A frozen rule preserves the initial weights through every observation,
even when the two input histories and hidden choices differ. -/
theorem frozen (rule : ∀ w s x k, (m.core w s x k).1 = w)
    (images : Nat → V) (i : Nat) : (before m start images i).weights = start.weights := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [before, advance, response, rule, ih]

section Examples

-- Only the last demonstration image differs. Every subsequent image
-- is held constant to exclude new differences from guest feedback.
private def shown (i : Nat) := decide (i = 5)
private def covered (_ : Nat) := false

private def transient : Model Unit Nat Bool Bool Bool Bool :=
  ⟨fun _ image => ((), image), fun w old x _ => (w, x, some old)⟩
private def seed : State Unit Nat Bool Bool := ⟨(), 7, false, some true⟩

/-- A one-step trace alone changes the first physical choice. After the
different pending copies are consumed even the full checkpoints agree.
No weight ever changes and the model has no task or success variable. -/
theorem transient_example :
    (∀ w s x k, (transient.core w s x k).1 = w) ∧
    shown 6 = covered 6 ∧
    sent transient seed shown 6 = some true ∧ sent transient seed covered 6 = some false ∧
    sent transient seed shown 7 = sent transient seed covered 7 ∧
    before transient seed shown 8 = before transient seed covered 8 :=
  ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem forgotten (i : Nat) :
    before transient seed shown (8+i) = before transient seed covered (8+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have view : shown (8+i) = covered (8+i) := by
      simp [shown, covered, show 8+i ≠ 5 by omega]
    rw [Nat.add_succ, before, before, ih, view]

private def delayed : Model Bool Nat Unit Bool Bool Bool :=
  ⟨fun old image => (image, old), fun w _ x _ => (w, (), some x)⟩
private def initial : State Bool Nat Unit Bool := ⟨false, 7, (), some true⟩

/-- Even the entire non-receptor state can agree at the handover.
A delay confined to the receptor suffices. -/
theorem receptor_example :
    let a := before delayed initial shown 6
    let b := before delayed initial covered 6
    a.weights = b.weights ∧ a.internal = b.internal ∧ a.pending = b.pending ∧
    a.receptor ≠ b.receptor ∧ sent delayed initial shown 6 ≠ sent delayed initial covered 6 :=
  ⟨rfl, rfl, rfl, by decide, by decide⟩

end Examples
end Research.TerminalContrast
