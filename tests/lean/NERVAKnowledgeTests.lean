import Knowledge
import NERVAKnowledge
import NERVA.Learning.Competition
import NERVA.Runtime.Events

/-! # Beweistests für die Integration der Wissenssammlung in NERVA -/

open Knowledge.Foundations.Systems

private theorem initialWeightValid :
    NERVA.WeightBounds.standard.min ≤ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ NERVA.WeightBounds.standard.max := by
  norm_num [NERVA.WeightBounds.standard]

-- Die Grenzen bleiben für beliebige Folgen erhalten, auch für wechselnde Vorzeichen.
example (updates : List ℝ) :
    0 ≤ run (NERVAKnowledge.weightSystem NERVA.WeightBounds.standard (1 / 2)) updates ∧
      run (NERVAKnowledge.weightSystem NERVA.WeightBounds.standard (1 / 2)) updates ≤ 1 :=
  NERVAKnowledge.weightSystem_run_mem _ _ initialWeightValid updates

-- Ein Nullschritt ändert weder den aktuellen Zustand noch den späteren Readout.
example (continuation : List ℝ) :
    run (NERVAKnowledge.weightSystem NERVA.WeightBounds.standard (1 / 2))
      (0 :: continuation) =
      run (NERVAKnowledge.weightSystem NERVA.WeightBounds.standard (1 / 2)) continuation := by
  let sys := NERVAKnowledge.weightSystem NERVA.WeightBounds.standard (1 / 2)
  change sys.readout (run sys ([0] ++ continuation)) =
    sys.readout (run sys ([] ++ continuation))
  apply history_collision
  exact NERVA.softUpdate_zero _ _ initialWeightValid

-- Dieselbe lokale Information reicht nicht für zwei widersprüchliche Zielreaktionen.
example : ¬ Knowledge.Foundations.Locality.FactorsThrough
    (fun _ : Bool => ()) (fun state => state) :=
  Knowledge.Foundations.Locality.impossible_local_target
    (fun _ : Bool => ()) (fun state => state) false true rfl (by decide)

example (scale : ℝ) : NERVA.projectWeight 0 scale = 0 :=
  NERVA.projectWeight_zero scale

example (emit : NERVA.SimTime) : emit < NERVA.arrivalTime emit 5 :=
  NERVA.arrivalTime_strict emit (by decide)
