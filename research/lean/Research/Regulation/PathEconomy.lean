module

public import Research.AESM.WiringEconomy
public import Research.Scaling.ScalingLaws

@[expose] public section

/-! LR-0079. Cost coefficients convert inputs to one common unit per
observation horizon. Cost is an external diagnostic. Positive delays
are summed along a serial path with multiplicity. -/
namespace Research.Regulation.PathEconomy

open Scaling.ScalingLaws

structure Edge where
  maintenance : ℝ
  frequency : ℝ
  length : ℝ
  delay : ℕ

noncomputable def fee (a b : ℝ) (e : Edge) := e.maintenance + a*e.frequency + b*e.length
noncomputable def cost (a b : ℝ) (path : List Edge) := (path.map (fee a b)).sum
def duration (path : List Edge) := (path.map Edge.delay).sum

theorem serial (a b : ℝ) (p q : List Edge) :
    cost a b (p ++ q) = cost a b p + cost a b q ∧
    duration (p ++ q) = duration p + duration q := by
  simp [cost,duration]

theorem totals (a b : ℝ) (p : List Edge) :
    cost a b p = (p.map Edge.maintenance).sum +
      a * (p.map Edge.frequency).sum + b * (p.map Edge.length).sum := by
  induction p with
  | nil => simp [cost]
  | cons h t ih =>
    rw [show cost a b (h::t) = fee a b h + cost a b t by simp [cost],ih]
    simp only [fee,List.map_cons,List.sum_cons]
    ring

theorem path_limit (a b : ℝ) (p : List Edge) (pos : ∀ e ∈ p, 0 < e.delay)
    {m : ℝ} (rate : ∀ e ∈ p, m ≤ fee a b e) :
    p.length ≤ duration p ∧ (p.length:ℝ)*m ≤ cost a b p := by
  induction p with
  | nil => simp [duration,cost]
  | cons h t ih =>
    obtain ⟨d,c⟩ := ih (fun e he => pos e (List.mem_cons_of_mem _ he))
      (fun e he => rate e (List.mem_cons_of_mem _ he))
    have x := pos h (by simp)
    have y := rate h (by simp)
    rw [show cost a b (h::t) = fee a b h + cost a b t by simp [cost],
        show duration (h::t) = h.delay + duration t by simp [duration],List.length_cons]
    exact ⟨by omega,by push_cast; linarith⟩

theorem longer_but_cheaper :
    ∃ direct first second : Edge, first.length < direct.length ∧ second.length < direct.length ∧
      direct.length = first.length + second.length ∧
      cost 1 1 [direct] < cost 1 1 [first,second] ∧
      duration [first,second] < duration [direct] :=
  ⟨⟨1,1,2,4⟩,⟨1,1,1,1⟩,⟨1,1,1,1⟩,by norm_num [cost,fee,duration]⟩

def perSuccess (spent wins : ℕ) : Option ℚ :=
  if wins = 0 then none else some ((spent:ℚ)/wins)

theorem failed_trials_cost {wins : ℕ} (ok : 0 < wins) (paid : ℕ) {failure : ℕ}
    (costly : 0 < failure) :
    (paid:ℚ)/wins < ((paid + failure:ℕ):ℚ)/wins ∧ perSuccess failure 0 = none := by
  exact ⟨div_lt_div_of_pos_right (by exact_mod_cast (show paid < paid + failure by omega))
    (by positivity),rfl⟩

noncomputable def reference (c α n : ℝ) := c * n ^ α

theorem scale_ratio {c n k : ℝ} (α : ℝ) (base : 0 < c) (size : 0 < n) (factor : 0 < k) :
    reference c α (k*n) / reference c α n = k^α := by
  simpa [reference,power] using ratio (ref:=1) α base zero_lt_one size factor

theorem fits_budget (a budget : ℕ) (c α : ℝ) :
    a + ⌈reference c α a⌉₊ ≤ budget ↔ a ≤ budget ∧ reference c α a ≤ ((budget-a:ℕ):ℝ) := by
  rw [← Nat.ceil_le]
  omega

theorem single_point {c : ℝ} (pos : 0 < c) :
    reference c 1 1 = reference c 2 1 ∧ reference c 1 2 < reference c 2 2 := by
  norm_num [reference,Real.rpow_two]
  linarith

end Research.Regulation.PathEconomy
