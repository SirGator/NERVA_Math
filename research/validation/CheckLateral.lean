import Research.Perception.LateralField
import Research.Perception.LateralPools
import Research.Perception.LateralRecall
import Research.Perception.LateralReserve
import Research.Perception.LateralSeparation

open Research.Perception
open Research.AESM.GrowthEfficiency Research.Regulation.PatternSeparation

section Pools

open LateralPools

example : Fintype.card Pool = 96 ∧ Fintype.card Edge = 768 := ⟨fixed_resources.1,fixed_resources.2.1⟩
example : column .own 7 = 7 ∧ column .near 7 = 5 ∧ column .far 7 = 3 := by decide
example : column .near 2 = 0 ∧ column .far 4 = 0 := by decide

def lastEdge : Edge := ((3,3,5),1,1,true)

example : target .near lastEdge = ((5,7,5),true) := by decide
example : incoming .far ((3,7,5),true) = lastEdge := by decide
example : Fintype.card Branch = 8 := by decide

example : nominal (9/10) (3/5) = 3/2 := by norm_num [nominal]
example : ¬ nominal (9/10) (1/2) ≤ 3/2 := by
  rw [under_cap (by norm_num)]
  norm_num

end Pools

section Field

open LateralField

/-- Timing example in microseconds. The charge is illustrative. -/
noncomputable def event : Pulse := ⟨2,200,1/4,by norm_num⟩

example : residual event 1 1 180 380 = 0 := outside (by decide)
example : residual event 1 2 180 379 = 0 := late (by decide)
example : residual event 1 2 180 380 = 1/4 := arrives_now (by decide)
example : residual event 1 2 1380 380 = 0 := late (by decide)
example : residual event 1 2 1380 1580 = 1/4 := arrives_now (by decide)
example : residual event 1 2 180 1580 = 1/4 := delay_plateau rfl (by decide) (by decide)
example : residual event (9/10) 2 180 400 < residual event (9/10) 2 200 400 :=
  later_stronger (q:=9/10) (p:=event) (r:=2) (d:=180) (e:=200) (t:=400)
    (by constructor <;> norm_num) (by norm_num [event])
    (by decide) (by decide) (by decide)

example : load (∅ : Finset ℕ) (fun _ => event) (fun _ => 180) 1 2 380 = 0 :=
  no_access _ _ _ (by simp)

end Field

section Reserve

open LateralReserve

example : fits (1/5) (1/10) (1/5) (1/5) 1 := by norm_num [fits]
example : ¬ fits (1/5) (1/5) (1/5) (1/5) 1 := matched_burden le_rfl
example : ¬ ∃ g, fits (1/4) 0 (1/8) 0 g := by
  rw [feasible (by norm_num) le_rfl]
  norm_num
example : ∃ g, fits 0 (1/4) 0 (1/8) g := by
  rw [feasible le_rfl (by norm_num)]
  norm_num
example : ∃ g, fits 0 (-1/10) 0 0 g := ⟨0,by norm_num [fits]⟩
example : ¬ ∃ g, fits (-1/10) 0 0 1 g :=
  fun ⟨_,h⟩ => weak_impossible (by norm_num) le_rfl h
example : fits (1/4) (1/5) (1/5) (1/4) 1 ∧
    ¬ fits (1/4) (1/5) (1/5) (1/4) (9/5) :=
  ⟨middle_only.2.1,middle_only.2.2.2⟩

end Reserve

section Masks

open LateralSeparation

def p : Probe := ⟨{0,1},{1,2}⟩
def q : Probe := ⟨{1,3},{2,4}⟩
example : improvements p q = 5 ∧ impairments p q = 1 := by decide

example : effective p < effective q := by
  rw [turnover_iff (by decide) (by decide)]
  decide

example : effective ⟨{0},∅⟩ ≤ effective p := no_gain_if_silent (by decide)
example : effective ⟨∅,∅⟩ < effective p := (once_silent (by decide)).mpr (by decide)

end Masks

section Recognition

open LateralRecall Research.Conditioning.Mixture
open scoped RealInnerProductSpace
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def first : Plane := EuclideanSpace.single 0 1
def second : Plane := EuclideanSpace.single 1 1

example : score first first = 1 := own_score (by simp [first])
example : score first second = 0 := by
  simp [score,normalized,first,second,EuclideanSpace.inner_single_left]

example : ¬ wins first (fun _ : Bool => first) true :=
  tied_reference (j:=false) (by decide) rfl

example : ¬ stable 1 first (fun b : Bool => if b then first else second) true :=
  no_reserve (by simp [first])

example : score ((1/100 : ℝ) • first) first = 1 := by
  rw [unchanged _ _ (by norm_num), own_score (by simp [first])]

example : ‖contrast first second‖ ^ 2 = 2 := by
  rw [contrast,norm_sub_sq_real]
  norm_num [normalized,first,second,EuclideanSpace.inner_single_left]

example : ∀ z : Plane, ‖z‖ ≤ 1/2 → score (first+z) second < score (first+z) first := by
  rw [robust_pair (by norm_num)]
  have len : ‖contrast first second‖ ^ 2 = 2 := by
    rw [contrast,norm_sub_sq_real]
    norm_num [normalized,first,second,EuclideanSpace.inner_single_left]
  have dot : ⟪first, contrast first second⟫ = 1 := by
    norm_num [contrast,inner_sub_right,normalized,first,second,EuclideanSpace.inner_single_left]
  rw [dot]
  nlinarith

end
end Recognition
