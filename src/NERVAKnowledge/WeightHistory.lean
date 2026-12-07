import Knowledge.Foundations.Systems
import NERVA.Learning.WeightUpdate

/-! # Endliche Folgen von NERVA-Gewichtsaktualisierungen -/

namespace NERVAKnowledge

open Knowledge.Foundations.Systems

/-- Modelliert einen Lernkanal als Folge der formalen NERVA-Gewichtsaktualisierungen. -/
noncomputable def weightSystem (bounds : NERVA.WeightBounds) (initial : ℝ) :
    System ℝ ℝ ℝ where
  initial := initial
  step := NERVA.softUpdate bounds
  readout := id

/-- Aus einem gültigen Anfangsgewicht bleiben alle erreichbaren Gewichte in den Grenzen. -/
theorem weightSystem_invariant (bounds : NERVA.WeightBounds) (initial : ℝ)
    (h : bounds.min ≤ initial ∧ initial ≤ bounds.max) :
    Invariant (weightSystem bounds initial) (fun w => bounds.min ≤ w ∧ w ≤ bounds.max) :=
  invariant_induction (weightSystem bounds initial) _ h
    (fun w delta hw => NERVA.softUpdate_mem bounds w delta hw)

/-- Variante der Invariante für eine explizite endliche Testfolge. -/
theorem weightSystem_run_mem (bounds : NERVA.WeightBounds) (initial : ℝ)
    (h : bounds.min ≤ initial ∧ initial ≤ bounds.max) (updates : List ℝ) :
    bounds.min ≤ run (weightSystem bounds initial) updates ∧
      run (weightSystem bounds initial) updates ≤ bounds.max :=
  weightSystem_invariant bounds initial h _ ⟨updates, rfl⟩

end NERVAKnowledge
