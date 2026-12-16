module

public import Research.Perception.SensoryAdaptation
public import Research.Perception.FunctionalSpecialization
public import Research.Conditioning.Allocation

@[expose] public section

/-! LR-0089. Contact accounting and threshold transfer in a single volley.
Sources and targets are disjoint copies even when they have the same indices.
Test volleys are specified externally. There is no learning in this counterexample. -/

namespace Research.Perception.RelayTransfer

open Finset
open Research.Conditioning.Allocation

section Budget
variable {S T : Type*} [Fintype S] [Fintype T]

/-- Boolean adjacency rules out parallel contacts. -/
def inputs (wire : S → T → Bool) (j : T) : ℕ :=
  (univ.filter fun i => wire i j).card

def outputs (wire : S → T → Bool) (i : S) : ℕ :=
  (univ.filter fun j => wire i j).card

def received (wire : S → T → Bool) (active : Finset S) (j : T) : ℕ :=
  (active.filter fun i => wire i j).card

theorem delivered (wire : S → T → Bool) (active : Finset S) :
    ∑ j, received wire active j = ∑ i ∈ active, outputs wire i := by
  simp only [received, outputs, card_filter]
  rw [sum_comm]

theorem budget (wire : S → T → Bool) :
    ∑ j, inputs wire j = ∑ i, outputs wire i :=
  delivered wire univ

theorem equal_dose (a b : S → T → Bool) (same : ∀ i, outputs a i = outputs b i)
    (active : Finset S) :
    ∑ j, received a active j = ∑ j, received b active j := by
  rw [delivered, delivered]
  exact sum_congr rfl fun i _ => same i

theorem transfer_ceiling (wire : S → T → Bool) (active : Finset S)
    {d t : ℕ} (regular : ∀ i ∈ active, outputs wire i = d) (positive : 0 < t) :
    (eligible (received wire active) t).card ≤ min (Fintype.card T) (active.card * d / t) := by
  apply packed_limit _ _ positive
  rw [delivered, sum_congr rfl regular, sum_const, smul_eq_mul]

end Budget

/-- Two projections onto a ring, differing only by a permutation of the sources. -/
def ring (i j : Fin 4) : Bool := decide (j = i ∨ j = i + 1)
def spread (i : Fin 4) := ring (Equiv.swap 1 2 i)

def first : Finset (Fin 4) := {0, 1}
def second : Finset (Fin 4) := {2, 3}

/-- Four sources, four targets and eight identical contacts in both graphs.
Every single source and target has degree two. -/
theorem matched :
    (∀ i, inputs ring i = 2 ∧ inputs spread i = 2 ∧
          outputs ring i = 2 ∧ outputs spread i = 2) ∧
    ∑ i, inputs ring i = 8 ∧ ∑ i, inputs spread i = 8 := by decide

theorem all_matched (active : Finset (Fin 4)) :
    ∑ j, received ring active j = ∑ j, received spread active j :=
  equal_dose _ _ (fun i => (matched.1 i).2.2.1.trans (matched.1 i).2.2.2.symm) active

/-- One high threshold separates these two test volleys on one graph.
The same threshold silences both on the degree-matched control. -/
theorem contact_counterexample :
    eligible (received ring first) 2 = {1} ∧ eligible (received ring second) 2 = {3} ∧
    eligible (received spread first) 2 = ∅ ∧ eligible (received spread second) 2 = ∅ := by
  decide

/-- Lowering the threshold recruits every target for either input.
With both volleys coincident even the high threshold recruits every target. -/
theorem recruitment_collision :
    eligible (received spread first) 1 = univ ∧ eligible (received spread second) 1 = univ ∧
    eligible (received spread (first ∪ second)) 2 = univ := by decide

theorem no_common_count_threshold (n : ℕ) :
    eligible (received spread first) n = eligible (received spread second) n := by
  have eq : ∀ j, received spread first j = received spread second j := by decide
  rw [funext eq]

/-- Only the vector of counts is handed to the decision rule. Any additional
state, including random draws, must be identical across the two probes. -/
theorem count_collision {X Y : Type*} (later : X → (Fin 4 → ℕ) → Y) (prior : X) :
    later prior (received spread first) = later prior (received spread second) := by
  have eq : ∀ j, received spread first j = received spread second j := by decide
  rw [funext eq]

section Competition

/-- Two reduced comparators, one to reach threshold and one to stay below it.
The perturbations are independent bounded errors at the respective inputs. -/
def exclusive (signal rival cut radius : ℝ) : Prop :=
  ∀ x y, |x| ≤ radius → |y| ≤ radius → cut ≤ signal + x ∧ rival + y < cut

variable {a b c d θ r : ℝ}

theorem robust_cut (noise : 0 ≤ r) :
    exclusive a b θ r ↔ b + r < θ ∧ θ ≤ a - r := by
  constructor
  · intro h
    obtain ⟨hit,miss⟩ := h (-r) r (by simp [abs_of_nonneg noise]) (abs_of_nonneg noise).le
    exact ⟨miss,by linarith⟩
  · rintro ⟨miss,hit⟩ x y hx hy
    rw [abs_le] at hx hy
    constructor <;> linarith

theorem single_margin (noise : 0 ≤ r) :
    (∃ limit, exclusive a b limit r) ↔ b + 2*r < a := by
  simp only [robust_cut noise, SensoryAdaptation.common_threshold_iff]
  constructor <;> intro h <;> linarith

/-- A fixed cutoff for the *two* contexts is a stronger requirement than
a robust change of preference. In context one A ought to respond, in two B. -/
theorem shared_margin (noise : 0 ≤ r) :
    (∃ limit, exclusive a b limit r ∧ exclusive d c limit r) ↔
      max b c + 2*r < min a d := by
  constructor
  · rintro ⟨limit,h₁,h₂⟩
    obtain ⟨u,v⟩ := (robust_cut noise).mp h₁
    obtain ⟨w,z⟩ := (robust_cut noise).mp h₂
    have low : max b c < limit - r := max_lt (by linarith) (by linarith)
    exact lt_min (by linarith) (by linarith)
  · intro h
    have ⟨l,u⟩ := lt_min_iff.mp h
    have b' := le_max_left b c
    have c' := le_max_right b c
    refine ⟨min a d - r, (robust_cut noise).mpr ⟨?_,?_⟩, (robust_cut noise).mpr ⟨?_,?_⟩⟩
    · linarith
    · linarith [min_le_left a d]
    · linarith
    · linarith [min_le_right a d]

theorem switch_implies_ranking (noise : 0 ≤ r)
    (left : exclusive a b θ r) (right : exclusive d c θ r) :
    ∀ x y z u, |x| ≤ r → |y| ≤ r → |z| ≤ r → |u| ≤ r →
      FunctionalSpecialization.splitPreference (a+x) (b+y) (c+z) (d+u) :=
  (FunctionalSpecialization.tolerance_iff _ _ _ _ _ noise).mpr
    ⟨(single_margin noise).mp ⟨θ,left⟩,(single_margin noise).mp ⟨θ,right⟩⟩

theorem ranking_insufficient :
    (∃ limit, exclusive 3 2 limit (1/4)) ∧ (∃ limit, exclusive 2 1 limit (1/4)) ∧
    ¬ (∃ limit, exclusive 3 2 limit (1/4) ∧ exclusive 2 1 limit (1/4)) := by
  norm_num [single_margin (by norm_num : (0:ℝ) ≤ 1/4),
    shared_margin (by norm_num : (0:ℝ) ≤ 1/4)]

/-- A common additive offset cannot let the weaker stream through alone. -/
theorem common_drive_blocked (noise : 0 ≤ r) (weak : a ≤ b) (offset : ℝ) :
    ¬ exclusive (a+offset) (b+offset) θ r := by
  intro h
  have := (single_margin noise).mp ⟨θ,h⟩
  linarith

theorem differential_iff (noise : 0 ≤ r) (x y : ℝ) :
    (∃ limit, exclusive (a+x) (b+y) limit r) ↔ b - a + 2*r < x - y := by
  rw [single_margin noise]
  constructor <;> intro h <;> linarith

end Competition
end Research.Perception.RelayTransfer
