import Research.Scaling.CapacityAudit
import Research.Scaling.Redundancy

open Research.Scaling.Activity
open Research.Scaling.CapacityAudit
open Research.Scaling.RobustCapacity

-- A physical address can survive a permutation of the contacts.
example : Function.Injective (transcript (Equiv.swap (0 : Fin 2) 1)) :=
  (addresses_exactly _).mpr (Equiv.swap (0 : Fin 2) 1).surjective

-- Equally many contacts as addresses can still omit a source.
example : ¬ Function.Injective (transcript (fun _ : Fin 2 => (0 : Fin 2))) := by
  intro h
  obtain ⟨_, eq⟩ := (addresses_exactly _).mp h 1
  exact (by decide : (0 : Fin 2) ≠ 1) eq

example : ¬ Function.Injective
    (id ∘ transcript (fun _ : Fin 1 => (0 : Fin 2))) :=
  missing_at_fixed_degree _ (by decide) id

-- Replication and constant extension preserve the distinct code count.
example : (codes (fun (b : Bool) (_ : Fin 4) => b)).card = 2 := by decide

example : (codes (fun b : Bool => (b, true))).card = 2 := by
  have equal := append_determined (id : Bool → Bool) (fun _ => true)
  exact equal.trans (by decide)

example :
    (codes (fun x : Fin 2 → Bool => (Finset.univ.filter fun i => x i).card)).card = 3 ∧
      (codes (id : (Fin 2 → Bool) → (Fin 2 → Bool))).card = 4 := by decide

-- Overlapping distortion sets are allowed within a label.
example : ∃ read : Bool → Bool, decodes (fun _ : Bool => Set.univ) (fun _ => true) read :=
  ⟨fun _ => true, fun _ _ _ => rfl⟩

example : ¬ ∃ read : Bool → Bool, decodes (fun _ : Bool => Set.univ) id read := by
  intro h
  have impossible : false = true := (decoder_iff _ _).mp h false true false
    (Set.mem_univ _) (Set.mem_univ _)
  exact Bool.false_ne_true impossible

-- First distinguishability and then existence of a robust observer.
example : ∃ read : Word 3 → Fin 2,
    decodes (fun i => {c | hammingDist (fun _ : Fin 3 => i == 1) c ≤ 1}) id read := by
  apply hamming_decoder (nonempty := by decide)
  intro a b distinct
  fin_cases a <;> fin_cases b <;> first | exact (distinct rfl).elim | decide

example : decodes (fun b : Bool => ({b} : Set Bool)) id id :=
  fun _ _ seen => seen

-- An exact code is objectively distinguishable even with a constant continuation.
example : (codes (id : Bool → Bool)).card = 2 ∧
    (codes (fun (_ : Bool) (_ : Unit) => false)).card = 1 := by decide

open Research.Perception.RelayTransfer Research.Conditioning.Allocation in
example :
    (codes (fun b : Bool => eligible (received ring (if b then first else second)) 2)).card = 2 ∧
    (codes (fun b : Bool => eligible (received spread (if b then first else second)) 2)).card = 1 := by
  exact ⟨matched_budgets_different_codes.1, matched_budgets_different_codes.2.1⟩
