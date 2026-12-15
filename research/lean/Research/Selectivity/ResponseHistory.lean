module

public import Research.AESM.GrowthEfficiency

@[expose] public section

/-! LR-0078. Each probe records the cells active for the original
direction A and for the competing direction B. No identity is replaced. -/
namespace Research.Selectivity.ResponseHistory

open AESM.GrowthEfficiency

abbrev Cells := Finset ℕ

def keep (x : Cells) (p : Probe) := x ∩ selectA p
def shared (x : Cells) (p : Probe) := (x ∩ p.a) ∩ p.b
def quiet (x : Cells) (p : Probe) := (x \ p.a) \ p.b
def reversed (x : Cells) (p : Probe) := (x \ p.a) ∩ p.b

theorem partition (x : Cells) (p : Probe) :
    (keep x p).card + (shared x p).card + (quiet x p).card + (reversed x p).card = x.card := by
  have split : keep x p = (x ∩ p.a) \ p.b := by
    ext i
    simp [keep,selectA]
    tauto
  rw [split]
  unfold shared quiet reversed
  have a := Finset.card_sdiff_add_card_inter x p.a
  have b := Finset.card_sdiff_add_card_inter (x ∩ p.a) p.b
  have c := Finset.card_sdiff_add_card_inter (x \ p.a) p.b
  omega

def survivors (x : Cells) : List Probe → Cells
  | [] => x
  | p :: ps => survivors (keep x p) ps

def firstCount (kind : Cells → Probe → Cells) (x : Cells) : List Probe → ℕ
  | [] => 0
  | p :: ps => (kind x p).card + firstCount kind (keep x p) ps

theorem survivor_iff (x : Cells) (ps : List Probe) (i : ℕ) :
    i ∈ survivors x ps ↔ i ∈ x ∧ ∀ p ∈ ps, i ∈ selectA p := by
  induction ps generalizing x with
  | nil => simp [survivors]
  | cons p ps ih =>
    rw [survivors,ih]
    simp [keep]
    tauto

theorem concatenate (x : Cells) (ps qs : List Probe) :
    survivors x (ps ++ qs) = survivors (survivors x ps) qs := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => exact ih (keep x p)

theorem first_loss_balance (x : Cells) (ps : List Probe) :
    (survivors x ps).card + firstCount shared x ps + firstCount quiet x ps +
      firstCount reversed x ps = x.card := by
  induction ps generalizing x with
  | nil => simp [survivors,firstCount]
  | cons p ps ih =>
    simp only [survivors,firstCount]
    have h := ih (keep x p)
    have one := partition x p
    omega

/-- A previously lost member of the initial population is selective
again. This is a point observation, not an assertion of lasting recovery. -/
def recovered (x : Cells) (ps : List Probe) (now : Probe) :=
  keep x now \ survivors x ps

theorem recovery_iff (x : Cells) (ps : List Probe) (now : Probe) (i : ℕ) :
    i ∈ recovered x ps now ↔
      i ∈ x ∧ i ∈ selectA now ∧ ∃ p ∈ ps, i ∉ selectA p := by
  simp [recovered,keep,survivor_iff]
  tauto

theorem endpoint_balance (x : Cells) (ps : List Probe) (now : Probe) :
    (survivors x (ps ++ [now])).card + (recovered x ps now).card = (keep x now).card := by
  have eq : survivors x (ps ++ [now]) = keep x now ∩ survivors x ps := by
    rw [concatenate]
    ext i
    simp [survivors,keep,survivor_iff]
    tauto
  rw [eq,add_comm]
  exact Finset.card_sdiff_add_card_inter _ _

theorem missed_interruption :
    ∃ (x : Cells) (first mid last : Probe),
      (survivors x [first,last]).card = 1 ∧ survivors x [first,mid,last] = ∅ ∧
      (recovered x [first,mid] last).card = 1 :=
  ⟨{0},⟨{0},∅⟩,⟨{0},{0}⟩,⟨{0},∅⟩,by decide⟩

/-- Exact first-failure identities for comparison with the experiment. -/
def firstSet (kind : Cells → Probe → Cells) (x : Cells) : List Probe → Cells
  | [] => ∅
  | p :: ps => kind x p ∪ firstSet kind (keep x p) ps

def exclusive (kind : Cells → Probe → Cells) :=
  ∀ x p, kind x p ⊆ x \ keep x p

theorem failure_types : exclusive shared ∧ exclusive quiet ∧ exclusive reversed := by
  simp only [exclusive,shared,quiet,reversed,keep,selectA,Finset.subset_iff,Finset.mem_inter,
    Finset.mem_sdiff]
  aesop

theorem first_subset {kind : Cells → Probe → Cells} (ok : exclusive kind) (x : Cells)
    (ps : List Probe) : firstSet kind x ps ⊆ x := by
  induction ps generalizing x with
  | nil => exact Finset.empty_subset _
  | cons p ps ih =>
    exact Finset.union_subset ((ok x p).trans Finset.sdiff_subset)
      ((ih (keep x p)).trans Finset.inter_subset_left)

theorem no_double_count {kind : Cells → Probe → Cells} (ok : exclusive kind) (x : Cells)
    (ps : List Probe) : (firstSet kind x ps).card = firstCount kind x ps := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    have dis : Disjoint (kind x p) (firstSet kind (keep x p) ps) := by
      rw [Finset.disjoint_left]
      exact fun _ h h' => (Finset.mem_sdiff.mp (ok x p h)).2 (first_subset ok _ _ h')
    rw [firstSet,Finset.card_union_of_disjoint dis,firstCount,ih]

theorem robust_split (s : Session) (middle : List Probe) :
    robustA s =
      (robustA s ∩ survivors (newA s) (middle ++ [s.trainedB])) ∪
      (robustA s ∩ recovered (newA s) middle s.trainedB) := by
  ext i
  rw [concatenate]
  simp only [survivors,recovered,keep,robustA,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
  tauto

end Research.Selectivity.ResponseHistory
