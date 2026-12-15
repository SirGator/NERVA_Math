import Research.LocalDynamics.Budget
import Research.Scaling.Feedback

/-! LR-0084. Tissue.response indexes the receiving cell first. Thus
an outgoing list here is a **column** of the legacy matrix. -/
namespace Research.LocalDynamics.Flow
open Tissue Budget Finset

noncomputable section

variable {V : Type*} [Fintype V]

def outgoing (w : Coupling V) (s : V) : Tissue.Field V := fun t => w t s
def OutBound (w : Coupling V) (q : ℝ) := ∀ s, mass (outgoing w s) ≤ q

def applyOutgoing (w r : Coupling V) (b : Tissue.Field V) : Coupling V :=
  fun t s => shrink (b s) (outgoing r s) (outgoing w s) t

theorem projected {w r : Coupling V} {b : Tissue.Field V}
    (valid : ∀ s, Legal (outgoing w s) (outgoing r s) (b s)) (s : V) :
    mass (outgoing (applyOutgoing w r b) s) ≤ b s :=
  bounded (valid s)

/-- Different graph sizes and contact identities are allowed at each time. -/
theorem variable_topology {n : ℕ → ℕ} (p r : ∀ k, Tissue.Field (Fin (n k)))
    (b : ℕ → ℝ) (valid : ∀ k, Legal (p k) (r k) (b k)) :
    ∀ k, mass (shrink (b k) (r k) (p k)) ≤ b k :=
  fun k => bounded (valid k)

theorem weighted_total {w : Coupling V} {b : Tissue.Field V}
    (limited : ∀ s, mass (outgoing w s) ≤ b s) (x : Tissue.Field V) :
    mass (response w x) ≤ ∑ s, b s * |x s| := by
  calc
    _ ≤ ∑ t, ∑ s, |w t s * x s| := sum_le_sum fun t _ => abs_sum_le_sum_abs _ _
    _ = ∑ s, mass (outgoing w s) * |x s| := by
      rw [sum_comm]
      simp only [mass,outgoing,sum_mul,abs_mul]
    _ ≤ _ := sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (limited s) (abs_nonneg _)

theorem total_gain {w : Coupling V} {q : ℝ} (limited : OutBound w q)
    (x : Tissue.Field V) : mass (response w x) ≤ q * mass x := by
  conv => rhs; rw [mass,mul_sum]
  exact weighted_total (b := fun _ => q) limited x

/-- Uniform column bound iff uniform one-step absolute mass gain.
The reverse implication uses a single activated source. -/
theorem total_iff (w : Coupling V) (q : ℝ) :
    OutBound w q ↔ ∀ x, mass (response w x) ≤ q * mass x := by
  refine ⟨fun h x => total_gain h x,?_⟩
  intro all s
  classical
  specialize all (fun u => if u = s then 1 else 0)
  simpa [response,mass,outgoing,apply_ite abs] using all

theorem target_iff (w : Coupling V) (q : ℝ) : RowBound w q ↔
    ∀ x, ActivityBound x 1 → ActivityBound (response w x) q :=
  row_bound_iff_unit_response

theorem switched {w : ℕ → Coupling V} {q : ℝ} (nonneg : 0 ≤ q)
    (cap : ∀ t, OutBound (w t) q) (x : Tissue.Field V) (n : ℕ) :
    mass (unforced w x n) ≤ q^n * mass x :=
  Scaling.Feedback.geometric (fun i => mass (unforced w x i)) q nonneg
    (fun i => total_gain (cap i) (unforced w x i)) n

theorem decay {w : ℕ → Coupling V} {q : ℝ} (small : q ∈ Set.Ico (0:ℝ) 1)
    (cap : ∀ t, OutBound (w t) q) (x : Tissue.Field V) :
    Filter.Tendsto (fun n => mass (unforced w x n)) Filter.atTop (nhds 0) :=
  Scaling.Feedback.decay _ q small
    (fun _ => sum_nonneg fun _ _ => abs_nonneg _)
    (fun i => total_gain (cap i) (unforced w x i))

/-- Two incoming contacts each from a separate source, no self-contact. -/
theorem convergence :
    ∃ w : Coupling (Fin 3), (∀ i, w i i = 0) ∧ OutBound w 1 ∧ ¬RowBound w 1 ∧
      response w (fun _ => 1) 0 = 2 := by
  refine ⟨fun i j => if i = 0 ∧ j ≠ 0 then 1 else 0,?_,?_,?_,?_⟩
  · intro i; simp
  · intro s
    fin_cases s <;> norm_num [mass,outgoing,Fin.sum_univ_succ]
  · intro cap
    specialize cap 0
    norm_num [Fin.sum_univ_succ] at cap
  · norm_num [response,Fin.sum_univ_succ]

theorem divergence :
    ∃ w : Coupling (Fin 3), (∀ i, w i i = 0) ∧ RowBound w 1 ∧ ¬OutBound w 1 := by
  obtain ⟨w,diag,out,notIn,_⟩ := convergence
  exact ⟨fun i j => w j i,diag,out,notIn⟩

/-- Both unit bounds allow a two-cycle in a signed-free linear system. -/
theorem bounded_cycle :
    ∃ (w : Coupling Bool) (x : Tissue.Field Bool),
      RowBound w 1 ∧ OutBound w 1 ∧ response w x ≠ x ∧ response w (response w x) = x := by
  refine ⟨fun i j => if i = j then 0 else 1, fun i => if i then 1 else 0,?_,?_,?_,?_⟩
  · intro i; cases i <;> norm_num [Fintype.sum_bool]
  · intro i; cases i <;> norm_num [mass,outgoing,Fintype.sum_bool]
  · intro h
    have := congrFun h true
    norm_num [response,Fintype.sum_bool] at this
  · funext i; cases i <;> norm_num [response,Fintype.sum_bool]

end
end Research.LocalDynamics.Flow
