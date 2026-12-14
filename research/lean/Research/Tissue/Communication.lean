import Research.Tissue.Regions

/-! Local communication can be studied through the arriving history of a
receiver, independent of the identities of the cells that produced it. -/
namespace Research.Tissue

variable {State Arrival Output World : Type*}

def follow (step : State → Arrival → State) (initial : State) (events : List Arrival) : State :=
  events.foldl step initial

theorem equivalent_arrivals_imply_equivalent_output
    (step : State → Arrival → State) (observe : State → Output)
    (initial : State) (history : World → List Arrival) {a b : World}
    (same : history a = history b) :
    observe (follow step initial (history a)) = observe (follow step initial (history b)) := by
  rw [same]

/-- An exact local reproduction of two different results is impossible
when their entire incoming event histories coincide. -/
theorem indistinguishable_worlds_obstruct_exact_readout
    (step : State → Arrival → State) (observe : State → Output)
    (initial : State) (history : World → List Arrival) (desired : World → Output)
    {a b : World} (same : history a = history b) (different : desired a ≠ desired b) :
    ¬ ∀ world, observe (follow step initial (history world)) = desired world := by
  intro exactReadout
  apply different
  rw [← exactReadout a, ← exactReadout b]
  exact equivalent_arrivals_imply_equivalent_output step observe initial history same

/-- A damped relay can still remove inhibition from its downstream
target. This is a counterexample to monotone suppression in a composed
network containing two successive inhibitory effects. -/
theorem composed_disinhibition {strength downstream reduction : ℝ}
    (hDownstream : 0 < downstream) (hReduction : 0 < reduction) :
    -downstream * strength < -downstream * (strength - reduction) := by
  nlinarith [mul_pos hDownstream hReduction]

end Research.Tissue
