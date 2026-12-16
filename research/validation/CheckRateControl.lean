import Research.Perception.RateAccess

open Research.Scaling.Activity
open Research.Perception.RateControl
open Research.Perception.RateStability
open Research.Perception.RateAccess
open Research.Perception.RelayAdaptation

/- Real-valued comparison cases. Values here are chosen to exercise both
sides of each boundary, independently of any measurement or calibration. -/

example : adapt 0.55 1.50 0.001 18 18 1 = 1 :=
  threshold_fixed _ _ (by constructor <;> norm_num)

example : adapt 0.55 1.50 0.001 18 0 0.55 = 0.55 := by norm_num [adapt,max_def,min_def]

example : follows 0.55 1.50 0.001 18 (fun _ => 1.50) (fun _ => 40) :=
  saturated (by norm_num) (by norm_num) (by norm_num)

example : factor (1/2) 1 3 = 1/2 := by norm_num [factor,max_def]

example : Band (1/2) 1 3 := by constructor <;> norm_num

example : ¬ Band (2/3) 1 3 := by
  intro invalid
  have := invalid.small
  norm_num at this

example : adapt (1/4) (3/4) 2 (1/2) (3/4) (1/4) = 3/4 ∧
    adapt (1/4) (3/4) 2 (1/2) (1/4) (3/4) = 1/4 := by
  norm_num [adapt,min_def,max_def]

example : response 1 3 (1/2) (1/2) 0 (3/4) (1/4) := by
  exact ⟨1,by constructor <;> norm_num,by norm_num⟩

example : maintain 0 100 8 1 = 1 := by norm_num [maintain,permitted,request,adapt,max_def,min_def]

example : maintain 0.001 0 3.999 1 = 1 := by
  norm_num [maintain,permitted,request,adapt,max_def,min_def]

example : maintain 0.001 0 4 1 = 0.982 := by
  norm_num [maintain,permitted,request,adapt,max_def,min_def]

example : maintain 0.001 25 0 1 = 1.007 := by
  norm_num [maintain,permitted,request,adapt,max_def,min_def]

example : maintain 0.002 0 4 1 = 0.965 := by
  norm_num [maintain,permitted,request,adapt,max_def,min_def]

example : maintain 0.002 100 0 1 = 1.035 := by
  norm_num [maintain,permitted,request,adapt,max_def,min_def]

example : maintain 0.002 0 4 0.56 = 0.55 ∧ maintain 0.002 100 0 1.49 = 1.50 := by
  norm_num [maintain,permitted,request,adapt,max_def,min_def]

example : maintain 0.002 0 4 1 < 1 ∧ ¬ maintain 0.002 0 3 1 < 1 := by
  rw [drop_iff (by norm_num) (by constructor <;> norm_num),
    drop_iff (by norm_num) (by constructor <;> norm_num)]
  norm_num

example : eligible (fun i => if i = 1 then 0 else 4) 3 = 2 := by
  rw [eligible, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  norm_num

example : ∀ x : ℕ → ℝ, x 0 = 1 →
    (∀ i < 13, x (i+1) = maintain 0.002 0 4 (x i)) → x 13 = 0.55 := by
  intro x start step
  rw [quiet_run (by norm_num : (0:ℝ) ≤ 0.002) (fun _ => 4) x
    (by rw [start]; constructor <;> norm_num) 13 step, start]
  norm_num [eligible,min_def,max_def]

example : ∀ x : ℕ → ℝ, x 0 = 1 →
    (∀ i < 4, x (i+1) = maintain 0.002 0 4 (x i)) →
    fires (x 4) 0 0.9 0 ∧ ¬ fires (x 4) 0 0.9 0.05 := by
  intro x start step
  rw [quiet_run (by norm_num : (0:ℝ) ≤ 0.002) (fun _ => 4) x
    (by rw [start]; constructor <;> norm_num) 4 step,start]
  norm_num [eligible,min_def,max_def,transfer_iff]

example : fires 0.55 0 0.55 0 ∧ ¬ fires 0.55 0.34 0.55 0 := by
  norm_num [transfer_iff]

example : ¬ fires (maintain 0.002 0 4 0.55) 0 0 0 :=
  no_rest_spike _ _ _ _ le_rfl le_rfl

example : fires 0 0 0 0 ∧ ¬ fires (1/1000) 0 0 0 := by norm_num [zero_boundary]

example : ¬ fires 1.3 0 0.8 0 ∧ fires 0.6 0 0.8 0 :=
  ⟨reassignment.2.2.1, reassignment.1⟩

/- Additional parameter check at η = 0.0008. These are counts of
maintenance events. A training block may contain several events. -/
example (a supply θ : ℝ) (nonneg : 0 ≤ a) (cap : θ ≤ 1.50) :
    θ - 0.0144 ≤ maintain 0.0008 a supply θ := by
  have req : -0.0144 ≤ request 0.0008 a := by
    exact le_max_of_le_right (le_min (by norm_num) (by linarith))
  have ok : -0.0144 ≤ permitted 0.0008 a supply := by
    rw [permitted]
    split
    · exact req
    · exact le_max_of_le_right req
  exact le_max_of_le_right (le_min (by linarith) (by linarith))

example (x : ℕ → ℝ) (start : x 0 = 1)
    (step : ∀ i < 32, x (i+1) = maintain 0.0008 0 4 (x i)) :
    x 31 = 0.5536 ∧ x 32 = 0.55 := by
  have atStep (n : ℕ) (h : n ≤ 32) := quiet_run (by norm_num : (0:ℝ) ≤ 0.0008)
    (fun _ => 4) x (by rw [start]; constructor <;> norm_num) n (fun i hi => step i (by omega))
  rw [atStep 31 (by decide),atStep 32 le_rfl,start]
  norm_num [eligible,min_def,max_def]
