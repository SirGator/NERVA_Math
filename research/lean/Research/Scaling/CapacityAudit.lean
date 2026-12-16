module

public import Research.Scaling.Activity
public import Research.Perception.RelayTransfer
public import Research.Scaling.RobustCapacity
public import Research.Scaling.TemporalCapacity

@[expose] public section

/-! Distinguish addressed receptor values, observed codes, robust external
classification and the outputs of a fixed downstream continuation. -/
namespace Research.Scaling.CapacityAudit

open Activity

section Images

variable {X C Y : Type*} [Fintype X] [DecidableEq C] [DecidableEq Y]

theorem image_comp (encode : X → C) (read : C → Y) :
    codes (read ∘ encode) = (codes encode).image read := by
  simp [codes, Finset.image_image]

theorem readout_bound [Fintype C] (encode : X → C) (read : C → Y) :
    (codes (read ∘ encode)).card ≤ (codes encode).card ∧
      (codes encode).card ≤ Fintype.card C := by
  rw [image_comp]
  exact ⟨Finset.card_image_le, Finset.card_le_univ _⟩

/-- This criterion uses the realized code range, not the whole type of
possible codes. Aliased inputs already equal under the first encoding
do not contribute a new strict loss. -/
theorem strict_loss_iff (encode : X → C) (read : C → Y) :
    (codes (read ∘ encode)).card < (codes encode).card ↔
      ∃ x y, encode x ≠ encode y ∧ read (encode x) = read (encode y) := by
  rw [image_comp]
  constructor
  · intro fewer
    obtain ⟨a, ha, b, hb, distinct, eq⟩ := Finset.exists_ne_map_eq_of_card_image_lt fewer
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨x, y, distinct, eq⟩
  · rintro ⟨x, y, distinct, eq⟩
    refine lt_of_le_of_ne Finset.card_image_le fun same => distinct ?_
    exact (Finset.card_image_iff.mp same)
      (Finset.mem_image_of_mem encode (Finset.mem_univ x))
      (Finset.mem_image_of_mem encode (Finset.mem_univ y)) eq

/-- An exact copy, a constant active extension, or another deterministic
feature of the existing code leaves the realized count unchanged. -/
theorem append_determined (encode : X → C) (extra : C → Y) :
    (codes (fun x => (encode x, extra (encode x)))).card = (codes encode).card := by
  let append (c : C) := (c, extra c)
  change (codes (append ∘ encode)).card = _
  rw [image_comp]
  exact Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

end Images

section Addressing

variable {Receptor Contact : Type*}

/-- Each contact transmits the value of its receptor once, separately from
every other contact; weights and downstream pooling are absent. -/
def transcript (source : Contact → Receptor) (input : Receptor → Bool) : Contact → Bool :=
  input ∘ source

theorem addresses_exactly (source : Contact → Receptor) :
    Function.Injective (transcript source) ↔ Function.Surjective source := by
  classical
  constructor
  · intro injective receptor
    by_contra absent
    let zero (_ : Receptor) := false
    let witness (i : Receptor) := decide (i = receptor)
    have same : transcript source zero = transcript source witness := by
      funext i
      have notHere : source i ≠ receptor := fun eq => absent ⟨i, eq⟩
      simp [transcript, zero, witness, notHere]
    have disagree := congrFun (injective same) receptor
    simp [zero, witness] at disagree
  · intro covered a b eq
    funext receptor
    obtain ⟨i, rfl⟩ := covered receptor
    exact congrFun eq i

theorem missing_at_fixed_degree {Receptor Contact : Type*} [Fintype Contact] [Fintype Receptor]
    (source : Contact → Receptor) (smaller : Fintype.card Contact < Fintype.card Receptor)
    {Y : Type*} (pool : (Contact → Bool) → Y) :
    ¬ Function.Injective (pool ∘ transcript source) := by
  intro injective
  have covered := (addresses_exactly source).mp fun _ _ eq => injective (congrArg pool eq)
  exact smaller.not_ge (Fintype.card_le_of_surjective source covered)

end Addressing

section Decoding

variable {X C Y : Type*}

/-- The observer must give the same label on every admissible observation
of each tested case. Different cases may share a task label. -/
def decodes (observation : X → Set C) (label : X → Y) (read : C → Y) : Prop :=
  ∀ x c, c ∈ observation x → read c = label x

theorem decoder_iff [Nonempty Y] (observation : X → Set C) (label : X → Y) :
    (∃ read, decodes observation label read) ↔
      ∀ x y c, c ∈ observation x → c ∈ observation y → label x = label y := by
  classical
  constructor
  · rintro ⟨read, correct⟩ x y c seesX seesY
    exact (correct x c seesX).symm.trans (correct y c seesY)
  · intro consistent
    let read (c : C) : Y :=
      if reachable : ∃ x, c ∈ observation x then label reachable.choose else Classical.arbitrary Y
    refine ⟨read, fun x c seen => ?_⟩
    have reachable : ∃ x, c ∈ observation x := ⟨x, seen⟩
    simp only [read, dite_eq_left reachable]
    exact consistent _ _ c (Classical.choose_spec reachable) seen

theorem support_restrict {wide narrow : X → Set C} {label : X → Y} {read : C → Y}
    (correct : decodes wide label read) (sub : ∀ x, narrow x ⊆ wide x) :
    decodes narrow label read :=
  fun x c observed => correct x c (sub x observed)

variable [Fintype X] [DecidableEq C] [DecidableEq Y]

theorem decoder_code_bound {observation : X → Set C} {label : X → Y} {read : C → Y}
    (correct : decodes observation label read) (encode : X → C)
    (center : ∀ x, encode x ∈ observation x) :
    (codes label).card ≤ (codes encode).card := by
  have factor : label = read ∘ encode := funext fun x => (correct x (encode x) (center x)).symm
  rw [factor, image_comp]
  exact Finset.card_image_le

omit [DecidableEq Y] in
/-- Compare behavioral tests under exactly the same starting state.
A downstream continuation may collapse codes an external observer can
differentiate. -/
theorem continuation_bound {State Probe : Type*} [DecidableEq (Probe → Y)]
    (encode : X → C) (run : State → C → Probe → Y) (start : State) :
    (codes (fun x => run start (encode x))).card ≤ (codes encode).card := by
  change (codes (run start ∘ encode)).card ≤ (codes encode).card
  rw [image_comp]
  exact Finset.card_image_le

end Decoding

/-- A nonempty finite Hamming code with the packing margin of LR-0074
admits an observer correct on all postulated radius-`t` errors. -/
theorem hamming_decoder {m n t : ℕ} (f : Fin m → RobustCapacity.Word n)
    (nonempty : 0 < m) (separated : RobustCapacity.separated f t) :
    ∃ read, decodes (fun i => {c | hammingDist (f i) c ≤ t}) id read := by
  let _ : Nonempty (Fin m) := ⟨⟨0, nonempty⟩⟩
  exact (decoder_iff _ _).mpr fun _ _ _ a b => RobustCapacity.corrects separated a b

open Perception.RelayTransfer Conditioning.Allocation in
/-- The degree-matched LR-0089 volleys yield two observed codes on the ring
and one on the rewired layout. Changing its threshold only recruits more. -/
theorem matched_budgets_different_codes :
    (codes (fun b : Bool => eligible (received ring (if b then first else second)) 2)).card = 2 ∧
    (codes (fun b : Bool => eligible (received spread (if b then first else second)) 2)).card = 1 ∧
    (codes (fun b : Bool => eligible (received spread (if b then first else second)) 1)).card = 1 ∧
    (eligible (received spread first) 2).card < (eligible (received spread first) 1).card ∧
    (eligible (received spread second) 2).card < (eligible (received spread second) 1).card := by
  decide

/-- The earlier equal-count witness gives a strict loss of observed codes
on the full two-bin alphabet. -/
theorem time_aggregation_loses_codes :
    (codes (fun x : Fin 2 → Bool => (Finset.univ.filter fun i => x i).card)).card <
      (codes (id : (Fin 2 → Bool) → (Fin 2 → Bool))).card := by
  let read (x : Fin 2 → Bool) := (Finset.univ.filter fun i => x i).card
  change (codes (read ∘ id)).card < _
  exact (strict_loss_iff id read).mpr TemporalCapacity.same_count

end Research.Scaling.CapacityAudit
