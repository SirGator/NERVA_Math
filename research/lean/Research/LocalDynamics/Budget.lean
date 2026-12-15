import Research.Tissue.Plasticity

/-! LR-0084. One index per outgoing contact of one neuron at a single
window boundary. A protected amount is an absolute magnitude, not an
extra input. The admissibility test concerns the proposed row at that
boundary. No implicit exception for newly created contacts. -/
namespace Research.LocalDynamics.Budget
open Tissue Finset

noncomputable section

variable {E : Type*} [Fintype E]

def mass (w : Tissue.Field E) := ∑ e, |w e|

def held (w requested : Tissue.Field E) : Tissue.Field E :=
  fun i => min |w i| (requested i)

def rest (w r : Tissue.Field E) : Tissue.Field E := fun i => |w i| - r i

structure Legal (w r : Tissue.Field E) (b : ℝ) : Prop where
  nonnegative : ∀ i, 0 ≤ r i
  covered : ∀ i, r i ≤ |w i|
  fits : rowTotal r ≤ b

/-- The nonnegative excess is projected by the existing scalar rule.
Only the orientation of a list of contacts is new at this level. -/
def shrink (b : ℝ) (r w : Tissue.Field E) : Tissue.Field E := fun i =>
  let z := r i + project (b-rowTotal r) (rest w r) i
  if w i < 0 then -z else z

variable {w r : Tissue.Field E} {b : ℝ}

theorem feasible (req : Tissue.Field E) (nn : ∀ i, 0 ≤ req i)
    (fits : rowTotal (held w req) ≤ b) : Legal w (held w req) b :=
  ⟨fun i => le_min (abs_nonneg _) (nn i),fun _ => min_le_left _ _,fits⟩

theorem no_reserve (w : Tissue.Field E) (hb : 0 ≤ b) : Legal w (fun _ => 0) b :=
  ⟨fun _ => le_rfl,fun _ => abs_nonneg _,by simpa [rowTotal] using hb⟩

/-- A fixed fraction of the absolute initial row is affordable at every
boundary if the present set of contact identities has that start budget. -/
theorem start_fraction (w initial : Tissue.Field E) {f : ℝ} (pos : 0 ≤ f)
    (fits : f * mass initial ≤ b) :
    Legal w (held w (fun i => f*|initial i|)) b := by
  apply feasible _ (fun i => mul_nonneg pos (abs_nonneg _))
  apply le_trans _ fits
  unfold rowTotal mass
  rw [mul_sum]
  exact sum_le_sum fun _ _ => min_le_right _ _

theorem impossible (r : Tissue.Field E) (excess : b < rowTotal r) :
    ¬∃ w, (∀ i, r i ≤ |w i|) ∧ mass w ≤ b := by
  rintro ⟨w,kept,limit⟩
  exact excess.not_ge ((sum_le_sum (s := univ) (fun i _ => kept i)).trans limit)

theorem rest_sum (w r : Tissue.Field E) : rowTotal (rest w r) = mass w - rowTotal r := by
  simp [rowTotal,rest,mass,sum_sub_distrib]

theorem magnitude (h : Legal w r b) (i : E) :
    |shrink b r w i| = r i + project (b-rowTotal r) (rest w r) i := by
  have pos := add_nonneg (h.nonnegative i)
    (project_nonnegative (sub_nonneg.mpr h.fits)
      (x := rest w r) (fun j => sub_nonneg.mpr (h.covered j)) i)
  unfold shrink
  dsimp only
  split <;> simp only [abs_neg,abs_of_nonneg pos]

theorem identity (w r : Tissue.Field E) (fits : mass w ≤ b) : shrink b r w = w := by
  have below : ¬ b - rowTotal r < rowTotal (rest w r) := by
    rw [rest_sum]; linarith
  funext i
  simp only [shrink,project,below,ite_false,rest]
  split
  · rename_i neg
    rw [abs_of_neg neg]
    ring
  · rename_i pos
    rw [abs_of_nonneg (le_of_not_gt pos)]
    ring

theorem proportional (h : Legal w r b) (high : b < mass w) (i : E) :
    |shrink b r w i| = r i + (|w i| - r i) * ((b-rowTotal r)/(mass w-rowTotal r)) := by
  rw [magnitude h,project,rest_sum,ite_eq_left (by linarith)]
  rfl

theorem factor (h : Legal w r b) (high : b < mass w) :
    (b-rowTotal r)/(mass w-rowTotal r) ∈ Set.Ico (0:ℝ) 1 := by
  have pos := sub_pos.mpr (lt_of_le_of_lt h.fits high)
  exact ⟨div_nonneg (sub_nonneg.mpr h.fits) pos.le,(div_lt_one pos).mpr (by linarith)⟩

theorem protected_floor (h : Legal w r b) (i : E) : r i ≤ |shrink b r w i| := by
  rw [magnitude h]
  exact le_add_of_nonneg_right (project_nonnegative (sub_nonneg.mpr h.fits)
    (fun j => sub_nonneg.mpr (h.covered j)) i)

theorem nonincreasing (h : Legal w r b) (i : E) : |shrink b r w i| ≤ |w i| := by
  rcases le_or_gt (mass w) b with fits | excess
  · rw [identity _ _ fits]
  rw [proportional h excess]
  have low := sub_nonneg.mpr (h.covered i)
  linarith [mul_le_of_le_one_right low (factor h excess).2.le]

theorem no_creation (h : Legal w r b) {i : E} (empty : w i = 0) : shrink b r w i = 0 := by
  have := nonincreasing h i
  simpa [empty] using this

theorem polarity (h : Legal w r b) (i : E) : 0 ≤ w i * shrink b r w i := by
  have pos := (abs_nonneg _).trans (magnitude h i).le
  unfold shrink
  dsimp only
  split
  · rename_i neg
    exact mul_nonneg_of_nonpos_of_nonpos neg.le (neg_nonpos.mpr pos)
  · rename_i nonneg
    exact mul_nonneg (le_of_not_gt nonneg) pos

theorem exact_mass (h : Legal w r b) : mass (shrink b r w) = min (mass w) b := by
  rcases le_or_gt (mass w) b with fits | excess
  · rw [identity _ _ fits,min_eq_left fits]
  rw [min_eq_right excess.le]
  have pos := sub_pos.mpr (lt_of_le_of_lt h.fits excess)
  unfold mass
  simp_rw [proportional h excess]
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib]
  change rowTotal r + (mass w - rowTotal r) * ((b-rowTotal r)/(mass w-rowTotal r)) = b
  rw [mul_div_cancel₀ _ pos.ne']
  ring

theorem bounded (h : Legal w r b) : mass (shrink b r w) ≤ b :=
  (exact_mass h).trans_le (min_le_right _ _)

theorem fixed_iff (h : Legal w r b) : shrink b r w = w ↔ mass w ≤ b :=
  ⟨fun fixed => fixed ▸ bounded h,identity w r⟩

theorem idempotent (h : Legal w r b) (next : Tissue.Field E) :
    shrink b next (shrink b r w) = shrink b r w :=
  identity _ _ (bounded h)

theorem zero_budget (h : Legal w r 0) : shrink 0 r w = fun _ => 0 := by
  have all := bounded h
  funext i
  have small : |shrink 0 r w i| ≤ mass (shrink 0 r w) :=
    single_le_sum (f := fun j => |shrink 0 r w j|) (fun j _ => abs_nonneg _) (mem_univ i)
  simpa using small.trans all

theorem rank_of_excess (h : Legal w r b) (positive : rowTotal r < b) (i j : E) :
    |shrink b r w i| - r i < |shrink b r w j| - r j ↔
      |w i|-r i < |w j|-r j := by
  rw [magnitude h,magnitude h,add_sub_cancel_left,add_sub_cancel_left]
  exact projection_preserves_relative_priority i j (sub_pos.mpr positive)

end
end Research.LocalDynamics.Budget
