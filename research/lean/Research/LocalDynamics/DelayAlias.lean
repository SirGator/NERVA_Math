module

public import Research.LocalDynamics.DelayConsistency

@[expose] public section

namespace Research.LocalDynamics.DelayAlias

open DelayTolerance DelayConsistency

inductive Lag where
  | one | two | three
  deriving DecidableEq

inductive Phase where
  | a | b

abbrev History := Bool × Bool × Bool

/-- History is ordered from the newest cue to the oldest. -/
def prediction (history : History) : Lag → Bool
  | .one => history.1
  | .two => history.2.1
  | .three => history.2.2

def histories : Phase → List History
  | .a => [(false, true, false), (true, false, true)]
  | .b => [(false, false, true), (true, true, false)]

def observedBlock (physical : Phase → Lag) (phase : Phase) : List (Measurement Lag) :=
  (histories phase).map fun history =>
    ⟨prediction history, some (prediction history (physical phase))⟩

def replay (physical : Phase → Lag) : List (List (Measurement Lag)) :=
  [observedBlock physical .a, observedBlock physical .b]

def stationary : Phase → Lag := fun _ => .one

def changing : Phase → Lag
  | .a => .three
  | .b => .two

/-- The measured history predictions and sensor values agree in both worlds. -/
theorem equal_observations : replay stationary = replay changing := rfl

theorem changing_never_one (phase : Phase) : changing phase ≠ .one := by
  cases phase <;> decide

theorem both_sensor_classes (phase : Phase) :
    (observedBlock changing phase).map Measurement.sensor = [some false, some true] := by
  cases phase <;> rfl

theorem stationary_disagreements :
    observedDifference (observedBlock stationary .a) .one .two = 2 ∧
    observedDifference (observedBlock stationary .a) .one .three = 0 ∧
    observedDifference (observedBlock stationary .b) .one .two = 0 ∧
    observedDifference (observedBlock stationary .b) .one .three = 2 := by decide

theorem stationary_loss_zero (phase : Phase) : loss (observedBlock stationary phase) .one = 0 := by
  cases phase <;> rfl

theorem stationary_certifies_one : LocallyCertified (replay stationary) .one := by
  constructor
  · intro other different block hmem
    have h : block = observedBlock stationary .a ∨ block = observedBlock stationary .b := by
      simpa [replay] using hmem
    rcases h with rfl | rfl <;> simp [stationary_loss_zero]
  · intro other different
    cases other with
    | one => exact (different rfl).elim
    | two => exact ⟨observedBlock stationary .a, by simp [replay], by decide⟩
    | three => exact ⟨observedBlock stationary .b, by simp [replay], by decide⟩

/-- With either block alone, one other lag also fits with zero loss. -/
theorem each_block_has_tied_rival (phase : Phase) :
    ∃ rival : Lag, rival ≠ .one ∧
      loss (observedBlock stationary phase) rival = loss (observedBlock stationary phase) .one := by
  cases phase with
  | a => exact ⟨.three, by decide, rfl⟩
  | b => exact ⟨.two, by decide, rfl⟩

theorem each_block_alone_uncertified (phase : Phase) :
    ¬ Certified (observedBlock stationary phase) .one := by
  intro certified
  obtain ⟨rival, different, tied⟩ := each_block_has_tied_rival phase
  have strict := certified_strict_minimizer certified different
  rw [tied] at strict
  exact (lt_irrefl _) strict

/-- The mixed physical schedule certifies lag one without ever using it. -/
theorem changing_certifies_one : LocallyCertified (replay changing) .one :=
  equal_observations ▸ stationary_certifies_one

end Research.LocalDynamics.DelayAlias
