module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Independent trajectories with adjacent samples at each edge

A tick sees a cell state and its own vector of synapse states. It may
read every synapse and alter every cell. Nothing requires linearity,
commutativity or associativity. The same contract can be applied to a
reverse tick when its required history is supplied as part of the input.
-/

@[expose] public section

namespace NERVA.Runtime.Interleaved

variable {B E : ℕ} {C S X A : Type}

/-- Edge-major storage in a batch of size B. -/
def slot (e : Fin E) (b : Fin B) : Fin (E * B) := finProdFinEquiv (e, b)

theorem index (e : Fin E) (b : Fin B) :
    (slot e b).val = B * e.val + b.val := Nat.add_comm _ _

theorem distinct {e f : Fin E} {a b : Fin B} :
    slot e a = slot f b ↔ e = f ∧ a = b := by
  simp [slot, finProdFinEquiv.injective.eq_iff]

/-- A batch has one neuron state per sample and a flat edge array. -/
structure Batch (B E : ℕ) (C S : Type) where
  cells : Fin B → C
  edges : Fin (E * B) → S

def sample (z : Batch B E C S) (b : Fin B) : C × (Fin E → S) :=
  (z.cells b, fun e => z.edges (slot e b))

def pack (z : Fin B → C × (Fin E → S)) : Batch B E C S where
  cells b := (z b).1
  edges k :=
    let p : Fin E × Fin B := finProdFinEquiv.symm k
    (z p.2).2 p.1

@[simp] theorem sample_pack (z : Fin B → C × (Fin E → S)) (b : Fin B) :
    sample (pack z) b = z b := by
  simp only [sample, pack, slot, Equiv.symm_apply_apply, Prod.mk.eta]

theorem pack_sample (z : Batch B E C S) :
    pack (fun b => sample z b) = z := by
  obtain ⟨cells, edges⟩ := z
  have inv (k : Fin (E * B)) :
      slot (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 = k :=
    finProdFinEquiv.apply_symm_apply k
  simp only [pack, sample, inv]

/-- Each thread sees only its sample's current state and stimulus. -/
def advance (step : C × (Fin E → S) → X → C × (Fin E → S))
    (z : Batch B E C S) (x : Fin B → X) : Batch B E C S :=
  pack (fun b => step (sample z b) (x b))

/-- Reading a sample after any prefix, including a replay from a saved
state, gives the same state as running that sample independently. -/
theorem trajectory (step : C × (Fin E → S) → X → C × (Fin E → S))
    (z : Batch B E C S) (xs : List (Fin B → X)) (b : Fin B) :
    sample (xs.foldl (advance step) z) b =
      (xs.map (fun x => x b)).foldl step (sample z b) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    simp [advance]

/-- No other lane can change this sample's response even when its
neighbours have a different history or input. -/
theorem independent (step : C × (Fin E → S) → X → C × (Fin E → S))
    (z w : Batch B E C S) (xs ys : List (Fin B → X)) (b : Fin B)
    (start : sample z b = sample w b)
    (inputs : xs.map (fun x => x b) = ys.map (fun y => y b)) :
    sample (xs.foldl (advance step) z) b = sample (ys.foldl (advance step) w) b := by
  rw [trajectory, trajectory, start, inputs]

/-- Ordered reductions also agree for a non-associative accumulator.
The caller supplies the same sample list in the same order per group. -/
theorem group_gradient (step : C × (Fin E → S) → X → C × (Fin E → S))
    (z : Batch B E C S) (xs : List (Fin B → X)) (e : Fin E)
    (ids : List (Fin B)) (add : A → S → A) (a : A) :
    (ids.map (fun b => (xs.foldl (advance step) z).edges (slot e b))).foldl add a =
    (ids.map (fun b =>
      ((xs.map (fun x => x b)).foldl step (sample z b)).2 e)).foldl add a := by
  have eq (b : Fin B) : (xs.foldl (advance step) z).edges (slot e b) =
      ((xs.map (fun x => x b)).foldl step (sample z b)).2 e :=
    congrArg (fun p => p.2 e) (trajectory step z xs b)
  simp_rw [eq]

end NERVA.Runtime.Interleaved
