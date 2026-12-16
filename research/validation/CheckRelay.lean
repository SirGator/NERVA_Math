import Research.Perception.RelayTransfer
import Research.Perception.RelaySymmetry
import Research.Perception.RelayAdaptation

open Research.Perception.RelayTransfer
open Research.Perception.RelaySymmetry
open Research.Perception.RelayAdaptation
open Research.Conditioning.Allocation

/- Count contacts and check that O and R are exchanged by routing. -/
example : Fintype.card (Vertex (Fin (8*8*3*2)) (Fin 96)) = 1248 ∧
    Fintype.card (Contact (Fin (8*8*3*2))) = 3456 := experiment_budget

example : Fintype.card (Contact (Fin 0)) = 0 := (resources (Fin 0) Unit).2

def shift (i : Bool) := !i
def groupOf (_ : Bool) := ()

example : target shift groupOf false (.feed true,true) = bank false false ∧
          target shift groupOf true (.feed true,true) = bank true false := by decide

example : paired (P:=Bool) (.reciprocal false,false) = (.reciprocal true,false) ∧
    paired (P:=Bool) (.feed false,false) = (.feed false,false) := by decide

example : separation (0,0,0) (3,0,4) = separation (0,0,0) (3,0,-4) :=
  (isometry (0,0,0) (3,0,4)).symm.trans (by norm_num [reflect])

/-- Count a single synchronous input volley with unit contributions. -/
def start : Vertex Bool Unit → ℕ
  | .inl _ => 1
  | .inr _ => 0

def pulse (_ : ℕ) (_ : Contact Bool) (x : ℕ) := x

example : incoming shift groupOf pulse false 0 start (bank false false) = 2 ∧
    incoming shift groupOf pulse true 0 start (bank false false) = 0 := by decide

example : incoming shift groupOf pulse false 0 start (bank true false) = 0 ∧
    incoming shift groupOf pulse true 0 start (bank true false) = 2 := by decide

/- Same dose and same degree at each endpoint can hide different codes. -/
example : ∑ j, received ring first j = 4 ∧ ∑ j, received spread first j = 4 := by decide

example : eligible (received ring first) 2 = {1} ∧
          eligible (received spread first) 2 = ∅ := by decide

example : eligible (received spread first) 1 = eligible (received spread second) 1 ∧
          eligible (received ring first) 2 ≠ eligible (received ring second) 2 := by decide

example : eligible (received spread (first ∪ second)) 2 = Finset.univ := by decide

/- Both the sign and strictness of the comparator margins matter. -/
example : exclusive (21/20) (9/10) 1 (1/20) := by
  rw [robust_cut (by norm_num)]
  norm_num

example : ¬ exclusive (21/20) (19/20) 1 (1/20) := by
  rw [robust_cut (by norm_num)]
  norm_num

example : ¬ ∃ limit, exclusive 3 2 limit 0 ∧ exclusive 2 1 limit 0 := by
  rw [shared_margin le_rfl]
  norm_num

example : ∃ limit, exclusive 3 2 limit (1/5) ∧ exclusive (5/2) 1 limit (1/5) := by
  rw [shared_margin (by norm_num)]
  norm_num

/- Model parameters, independent of calibration or readout. -/
example : fires 1 0 (6/5) (1/5) ∧ ¬ fires 1 (1/100) (6/5) (1/5) := by
  rw [suppression_band]
  norm_num

example : advance 0 0 8 true = 0 := by simp [advance]

example : advance (1/8) 0 8 true = Real.exp (-1) / 8 := by
  norm_num [advance,decay]
  ring

example : advance (1/8) (advance (1/8) 0 4 true) 4 false <
    advance (1/8) (advance (1/8) 0 4 false) 4 true :=
  early_late (by norm_num) (by norm_num)

example : ∀ t : ℝ, ¬ fires 1 (advance 0 (1/8) t false) 1 0 := by
  intro t
  rw [transfer_iff]
  have h := decay_positive t
  simp [advance,h]

example : ¬ ∃ limit, exclusive (1 - 0) (6/5 - 1/5) limit 0 := by
  rw [weaker_preferred _ _ _ _ _ le_rfl]
  norm_num

example : ∃ limit, exclusive (1 - 0) (6/5 - 3/10) limit (1/25) := by
  rw [weaker_preferred _ _ _ _ _ (by norm_num)]
  norm_num
