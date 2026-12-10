import Knowledge
import NERVAKnowledge
import NERVA.Learning.Competition
import NERVA.Runtime.Events
import Research.Model.PoolProjection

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

section FreeEnergyExamples

open NERVAKnowledge Reference.FreeEnergy

-- Bei Beobachtung `true` ist `true` der wahrscheinlichere Zustand (3/4).
private noncomputable def informativeBinary : GenerativeModel Bool Bool where
  joint := ⟨fun so => if so.1 = so.2 then 3 / 8 else 1 / 8,
    fun _ => by split <;> norm_num, by
      rw [Fintype.sum_prod_type]
      norm_num [Fintype.sum_bool]⟩

private theorem informativeEvidencePos : 0 < informativeBinary.evidence true := by
  norm_num [informativeBinary, GenerativeModel.evidence, Fintype.sum_bool]

private theorem informativePosterior :
    (informativeBinary.posterior true informativeEvidencePos).mass true = 3 / 4 := by
  norm_num [informativeBinary, GenerativeModel.posterior, GenerativeModel.evidence, Fintype.sum_bool]

private theorem informativeCellsPos (s : Bool) : 0 < informativeBinary.joint.mass (s, true) := by
  cases s <;> norm_num [informativeBinary]

example :
    let w : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
    freeEnergy informativeBinary true (weightInterpretation (standardWeightStep w (1 / 8))) <
      freeEnergy informativeBinary true (weightInterpretation w) := by
  intro w
  have hkernel : NERVA.maskedKernelReal 0 16 1 = 1 := by
    norm_num [NERVA.maskedKernelReal, NERVA.stdpKernelReal, NERVA.windowMaskReal_zero 16 (by norm_num)]
  have hroom : w.val + 1 / 8 ≤ (informativeBinary.posterior true informativeEvidencePos).mass true := by
    rw [informativePosterior]
    norm_num [w]
  simpa [hkernel] using maskedPairLTP_freeEnergy_decreases informativeBinary true
    informativeEvidencePos informativeCellsPos w (dt := 0) (window := 16) (tau := 1)
    (baseline := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hkernel]; norm_num) hroom

example :
    let w : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by constructor <;> norm_num⟩
    freeEnergy informativeBinary true (weightInterpretation w) <
      freeEnergy informativeBinary true (weightInterpretation (standardWeightStep w (1 / 8))) := by
  intro w
  apply softUpdate_freeEnergy_increases_from_posterior informativeBinary true
    informativeEvidencePos informativeCellsPos
  · rw [informativePosterior]
  · norm_num

end FreeEnergyExamples

section CompetitionExamples

open Research.PoolProjection

private noncomputable def saturatedPool : Fin 3 → ℝ := ![2, 1 / 10, 1 / 10]

-- Dasselbe gesättigte Testbeispiel wie in der Rust-Konkurrenzprojektion.
example : normalize saturatedPool 4 (by norm_num) = ![2, 1, 1] := by
  have hpositive : positive saturatedPool = Finset.univ := by
    ext i
    fin_cases i <;> norm_num [positive, saturatedPool]
  have hsum : (∑ i, NERVA.projectWeight (saturatedPool i) 10) = budget saturatedPool 4 := by
    rw [budget, hpositive]
    norm_num [Fin.sum_univ_succ, NERVA.effectiveBudget, saturatedPool, NERVA.projectWeight]
  rw [normalize_eq_of_sum saturatedPool 4 (by norm_num) 10 hsum]
  funext i
  fin_cases i <;> norm_num [saturatedPool, NERVA.projectWeight]

end CompetitionExamples
