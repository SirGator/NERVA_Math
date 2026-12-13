import Research.Model.TreeAssembly
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity

/-! Label-free competition among context profiles. A word's contribution
is its binary vector times a positive integer mass. Norms are taken
after adding the profiles of all members of a category. -/
namespace Research.CategoryMemory

open scoped RealInnerProductSpace
open Finset

noncomputable section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unit (z : E) := ‖z‖⁻¹ • z

theorem unit_bound (z : E) : ‖unit z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [unit,h]
  · have hn := norm_ne_zero_iff.mpr h
    simp [unit,norm_smul,hn]

theorem exact_direction (z : E) : ⟪z, unit z⟫ = ‖z‖ := by
  rw [unit,real_inner_smul_right,real_inner_self_eq_norm_sq]
  by_cases h : ‖z‖ = 0
  · simp [h]
  · field_simp

theorem projection (z u : E) (hu : ‖u‖ ≤ 1) : ⟪z,u⟫ ≤ ‖z‖ := by
  calc
    _ ≤ ‖⟪z,u⟫‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖z‖ * ‖u‖ := norm_inner_le_norm z u
    _ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg _) hu

variable {W C : Type*} [Fintype W] [Fintype C] [DecidableEq C]
variable (x : W → E) (a b : W → C)

def total (j : C) := ∑ i, if a i = j then x i else 0
def center (j : C) := unit (total x a j)
def objective := ∑ j : C, ‖total x a j‖
def score (u : C → E) := ∑ i, ⟪x i, u (a i)⟫

theorem regroup (u : C → E) :
    score x a u = ∑ j, ⟪total x a j,u j⟫ := by
  simp only [total,sum_inner,score]
  rw [Finset.sum_comm (s := (univ : Finset C))]
  apply sum_congr rfl
  intro i _
  symm
  rw [sum_eq_single (a i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem optimum : score x a (center x a) = objective x a := by
  simp only [regroup,objective,center,exact_direction]

theorem majorant (u : C → E) (h : ∀ j, ‖u j‖ ≤ 1) :
    score x a u ≤ objective x a := by
  rw [regroup,objective]
  exact sum_le_sum (fun j _ => projection _ _ (h j))

/-- Moving is allowed only for a strict improvement, even on ties. -/
def Improves : Prop := ∀ i, b i ≠ a i →
    ⟪x i, center x a (a i)⟫ < ⟪x i, center x a (b i)⟫

def Best : Prop := ∀ i j, ⟪x i, center x a j⟫ ≤ ⟪x i, center x a (b i)⟫

theorem strict_gain (h : Improves x a b) (change : b ≠ a) :
    objective x a < objective x b := by
  rw [← optimum x a]
  apply lt_of_lt_of_le _ (majorant x b (center x a) (fun j => unit_bound _))
  apply sum_lt_sum
  · intro i _
    by_cases hj : b i = a i
    · simp [hj]
    · exact (h i hj).le
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp change
    exact ⟨i,mem_univ _,h i hi⟩

theorem nondecreasing (h : Improves x a b) : objective x a ≤ objective x b := by
  by_cases change : b = a
  · exact change ▸ le_rfl
  · exact (strict_gain x a b h change).le

omit [Fintype C] in
theorem stationary (h : Best x a b) (hi : Improves x a b) :
    b = a ↔ Best x a a := by
  constructor
  · intro e
    exact e ▸ h
  · intro all
    funext i
    exact by_contra (fun he => (hi i he).not_ge (all i (b i)))

theorem finite_stage [DecidableEq W] (run : ℕ → W → C)
    (step : ∀ k, Improves x (run k) (run (k+1))) :
    ∃ k < Fintype.card C ^ Fintype.card W, run (k+1) = run k := by
  let m := Fintype.card (W → C)
  rw [← Fintype.card_fun]
  by_contra! h
  have rising : ∀ i j, i < j → j ≤ m →
      objective x (run i) < objective x (run j) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
      intro hi
      exact strict_gain x _ _ (step i) (h i hi)
    | succ j _ ih =>
      intro hj
      exact lt_of_lt_of_le (ih (by omega)) (nondecreasing x _ _ (step j))
  have distinct : Function.Injective (fun i : Fin (m+1) => run i.val) := by
    intro i j e
    apply Fin.ext
    change run i.val = run j.val at e
    rcases lt_trichotomy i.val j.val with l | r | l
    · exact False.elim ((rising _ _ l (by omega)).ne (congrArg (objective x) e))
    · exact r
    · exact False.elim ((rising _ _ l (by omega)).ne (congrArg (objective x) e.symm))
  have impossible := Fintype.card_le_of_injective _ distinct
  rw [Fintype.card_fin] at impossible
  exact Nat.not_succ_le_self m impossible

end Geometry

section Competition

/-- The nonnegative current and the squared size of the contact vector.
A silent, empty center uses denominator one. -/
structure Charge where
  current : ℕ
  squared : ℕ

def size (a : Charge) : ℕ := max 1 a.squared
def wins (a b : Charge) : Bool :=
  decide (a.current ^ 2 * size b < b.current ^ 2 * size a)

noncomputable def activation (a : Charge) : ℝ :=
  (a.current : ℝ) / Real.sqrt (size a)

theorem size_positive (a : Charge) : 0 < size a :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem zero_current_activation (a : Charge) (z : a.current = 0) : activation a = 0 := by
  simp [activation,z]

theorem squared_response (a : Charge) :
    activation a ^ 2 = (a.current : ℝ)^2 / (size a : ℝ) := by
  rw [activation,div_pow,Real.sq_sqrt (by positivity)]

theorem wins_iff (a b : Charge) : wins a b = true ↔ activation a < activation b := by
  have ha : 0 < (size a : ℝ) := by exact_mod_cast size_positive a
  have hb : 0 < (size b : ℝ) := by exact_mod_cast size_positive b
  have nonneg (c : Charge) : 0 ≤ activation c := by unfold activation; positivity
  rw [← sq_lt_sq₀ (nonneg a) (nonneg b),squared_response,squared_response,
    div_lt_div_iff₀ ha hb,wins,decide_eq_true_eq]
  norm_cast

variable {I : Type} (v : I → Charge)

def pick (i j : I) := if wins (v i) (v j) then j else i
def scan (i : I) (js : List I) := js.foldl (pick v) i

theorem pick_max (i j : I) :
    activation (v (pick v i j)) = max (activation (v i)) (activation (v j)) := by
  simp only [pick,wins_iff]
  split
  · exact (max_eq_right (by exact le_of_lt (by assumption))).symm
  · exact (max_eq_left (by exact le_of_not_gt (by assumption))).symm

theorem scan_bound (i : I) (js : List I) :
    activation (v i) ≤ activation (v (scan v i js)) := by
  induction js generalizing i with
  | nil => exact le_rfl
  | cons j js ih =>
    apply le_trans _ (ih (pick v i j))
    rw [pick_max]
    exact le_max_left _ _

theorem scan_covers (i : I) (js : List I) (j : I) (h : j ∈ js) :
    activation (v j) ≤ activation (v (scan v i js)) := by
  induction js generalizing i with
  | nil => simp at h
  | cons k ks ih =>
    rcases List.mem_cons.mp h with e|m
    · subst k
      apply le_trans _ (scan_bound v (pick v i j) ks)
      rw [pick_max]
      exact le_max_right _ _
    · exact ih (pick v i k) m

theorem strict_change (i : I) (js : List I) (h : scan v i js ≠ i) :
    activation (v i) < activation (v (scan v i js)) := by
  induction js generalizing i with
  | nil => exact False.elim (h rfl)
  | cons j js ih =>
    change scan v (pick v i j) js ≠ i at h
    change _ < activation (v (scan v (pick v i j) js))
    unfold pick at h ⊢
    split at h
    · rename_i gain
      rw [ite_eq_left gain]
      exact lt_of_lt_of_le ((wins_iff _ _).mp gain) (scan_bound v j js)
    · rename_i loss
      rw [ite_eq_right loss]
      exact ih i h

theorem retained (i : I) (js : List I) :
    scan v i js = i ↔ ∀ j ∈ js, activation (v j) ≤ activation (v i) := by
  constructor
  · intro eq j h
    simpa [eq] using scan_covers v i js j h
  · induction js with
    | nil => exact fun _ => rfl
    | cons j js ih =>
      intro h
      have le := h j (by simp)
      have same : pick v i j = i := by
        simp [pick,wins_iff,not_lt.mpr le]
      change scan v (pick v i j) js = i
      rw [same]
      exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk))

end Competition

section Bridge

variable {E W C : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype W] [DecidableEq C] (x : W → E) (a : W → C)
variable (v : W → C → Charge) (js : List C)

def assign (i : W) := scan (v i) (a i) js

/-- A measured current counts overlap with the unnormalized sum,
before multiplication by the word's positive mass. -/
theorem calibrated (z y : E) (c : Charge) (w : ℝ)
    (norm : (c.squared : ℝ) = ‖z‖^2)
    (response : ⟪y,z⟫ = w * (c.current : ℝ)) (positive : 0 < w) :
    ⟪y,unit z⟫ = w * activation c := by
  by_cases zero : c.squared = 0
  · have nz : ‖z‖ = 0 := by
      rw [zero,Nat.cast_zero] at norm
      nlinarith
    have hz := norm_eq_zero.mp nz
    rw [hz,inner_zero_right] at response
    have hc : c.current = 0 := by
      exact_mod_cast (mul_eq_zero.mp response.symm).resolve_left positive.ne'
    simp [hz,unit,zero_current_activation c hc]
  · have eq : size c = c.squared := max_eq_right (Nat.one_le_iff_ne_zero.mpr zero)
    rw [unit,real_inner_smul_right,response,activation,eq,norm,Real.sqrt_sq (norm_nonneg _)]
    ring

variable (weight : W → ℝ)
variable (matchup : ∀ i j, ⟪x i,center x a j⟫ = weight i * activation (v i j))

include matchup in
theorem improves_scan (pos : ∀ i, 0 < weight i) :
    Improves x a (assign a v js) := by
  intro i h
  rw [matchup,matchup]
  exact mul_lt_mul_of_pos_left (strict_change (v i) _ js h) (pos i)

include matchup in
theorem best_scan (pos : ∀ i, 0 < weight i) (all : ∀ j, j ∈ js) :
    Best x a (assign a v js) := by
  intro i j
  rw [matchup,matchup]
  exact mul_le_mul_of_nonneg_left (scan_covers (v i) _ js j (all j)) (pos i).le

include matchup in
theorem scan_gain [Fintype C] (pos : ∀ i, 0 < weight i)
    (change : assign a v js ≠ a) :
    objective x a < objective x (assign a v js) :=
  strict_gain x _ _ (improves_scan x a v js weight matchup pos) change

theorem permanent {S : Type} (f : S → S) (s : ℕ → S) (step : ∀ i, s (i+1) = f (s i))
    {n : ℕ} (fixed : s (n+1) = s n) (k : ℕ) : s (n+k) = s n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,step,ih,← step n,fixed]

end Bridge

section Transfer

variable {W C Y : Type} (a : W → C) (y : W → Y)

theorem necessary (read : C → Y) (correct : ∀ i, read (a i) = y i)
    (i j : W) (same : a i = a j) : y i = y j := by
  rw [← correct,← correct,same]

theorem recoverable [Nonempty Y] :
    (∃ read : C → Y, ∀ i, read (a i) = y i) ↔
      ∀ i j, a i = a j → y i = y j := by
  classical
  constructor
  · rintro ⟨read,ok⟩
    exact necessary a y read ok
  · intro h
    let read : C → Y := fun j =>
      if e : ∃ i, a i = j then y (Classical.choose e) else Classical.arbitrary Y
    refine ⟨read,fun i => ?_⟩
    have e : ∃ k, a k = a i := ⟨i,rfl⟩
    simp only [read,dite_eq_left e]
    exact h _ _ (Classical.choose_spec e)

theorem refinement {D : Type} (d : W → D) (read : C → Y) (ok : ∀ i, read (a i) = y i) :
    ∃ improved : C × D → Y, ∀ i, improved (a i,d i) = y i :=
  ⟨fun p => read p.1,ok⟩

theorem matched_shuffle [Fintype W] (n : W → ℕ) (p : W ≃ W)
    (same : ∀ i, n (p i) = n i) (f : C → ℕ → ℕ) :
    ∑ i, f (a (p i)) (n i) = ∑ i, f (a i) (n i) := by
  convert p.sum_comp (fun i => f (a i) (n i)) using 1
  simp [same]

theorem ceiling {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype W] [Fintype C] [DecidableEq C] (x : W → E) :
    objective x a ≤ ∑ i, ‖x i‖ := by
  rw [← optimum,score]
  exact sum_le_sum (fun i _ => projection _ _ (unit_bound _))

theorem maximal_collision :
    ∃ a : Bool → Bool, (∀ b : Bool → Bool, objective (fun _ : Bool => (1 : ℝ)) b ≤
        objective (fun _ : Bool => (1 : ℝ)) a) ∧
        ¬ ∃ read : Bool → Bool, ∀ i, read (a i) = i := by
  refine ⟨fun _ => false, fun b => ?_, ?_⟩
  · apply le_trans (ceiling b (fun _ => (1 : ℝ)))
    norm_num [objective,total,Fintype.sum_bool]
  · rintro ⟨read,h⟩
    exact Bool.false_ne_true ((h false).symm.trans (h true))

end Transfer

end Research.CategoryMemory
