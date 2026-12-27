module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Contributions of windows of local plasticity

A score is measured on one fixed input history. The set argument selects
the windows in which new writes are allowed. A list gives an order for
*adding* windows to the enabled set in a series of independent runs.
It never permutes the actual stimulus sequence. In particular the score
may include the effect of earlier writes on later release decisions.
-/

@[expose] public section

namespace NERVA.Dynamics.WriteWindows

noncomputable section

variable {W : Type} [DecidableEq W] (score : Finset W → ℝ)

/-- Accumulate the increments due to one specified window. Repeated
insertions do not change the enabled set and hence have zero effect. -/
def credit (w : W) (s : Finset W) : List W → ℝ
  | [] => 0
  | u :: us =>
    (if w = u then score (insert u s) - score s else 0) +
      credit w (insert u s) us

/-- Independence of one window for every setting of the others
implies zero contribution in every ordering. A null effect when all
other windows are active would be a weaker assumption. -/
theorem inactive (w : W) (h : ∀ s, score (insert w s) = score s)
    (s : Finset W) (xs : List W) : credit score w s xs = 0 := by
  induction xs generalizing s with
  | nil => rfl
  | cons u us ih =>
    rw [credit, ih]
    by_cases hw : w = u
    · subst u
      simp [h]
    · simp [hw]

variable [Fintype W]

/-- Every path accounts exactly for the difference between its two
endpoints, regardless of interactions or sign changes. -/
theorem sum_credit (s : Finset W) (xs : List W) :
    ∑ w, credit score w s xs = score (s ∪ xs.toFinset) - score s := by
  induction xs generalizing s with
  | nil => simp [credit]
  | cons u us ih =>
    simp only [credit, Finset.sum_add_distrib, ih, List.toFinset_cons]
    have heq : insert u s ∪ us.toFinset = s ∪ insert u us.toFinset := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [heq]
    simp

variable {O : Type} [Fintype O] (paths : O → List W)

/-- The experiment averages over all permutations. A sampled family of
complete paths also preserves the total, though individual estimates
can change. -/
def meanCredit (w : W) :=
  (∑ p, credit score w ∅ (paths p)) / (Fintype.card O : ℝ)

theorem sum_meanCredit [Nonempty O] (covers : ∀ p, (paths p).toFinset = Finset.univ) :
    ∑ w, meanCredit score paths w = score Finset.univ - score ∅ := by
  unfold meanCredit
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [sum_credit, covers, Finset.empty_union]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card O : ℝ) ≠ 0 := by positivity
  apply (div_eq_iff hn).2
  ring

omit [Fintype W] in
/-- Later generation cannot contribute to a score computed at the
earlier question if changing that window leaves every prefix score
unchanged. This also covers a score depending on several earlier
windows jointly. -/
theorem inactive_meanCredit (w : W) (h : ∀ s, score (insert w s) = score s) :
    meanCredit score paths w = 0 := by
  simp [meanCredit, inactive score w h]

variable {Z : Type} (tick : Z → W → Bool → Z)

/-- Execute a fixed prefix of physical time labels. The state may also
carry the stimulus schedule, the current time, and all previous local
detector states. A false bit suspends writing only. -/
def execute (s : Finset W) (z : Z) : List W → Z
  | [] => z
  | x :: xs => execute s (tick z x (decide (x ∈ s))) xs

omit [Fintype W] in
theorem unchanged_prefix (s : Finset W) (w : W) (z : Z) (xs : List W) (later : w ∉ xs) :
    execute tick (insert w s) z xs = execute tick s z xs := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    have h : x ≠ w ∧ w ∉ xs := by simpa [eq_comm] using later
    simp only [execute, Finset.mem_insert, h.1, false_or, ih _ h.2]

omit [Fintype W] in
/-- If the generative window starts after the first decision, its
average contribution to every score of that decision is zero. -/
theorem later_zero (w : W) (z : Z) (xs : List W) (later : w ∉ xs) (observe : Z → ℝ) :
    meanCredit (fun s => observe (execute tick s z xs)) paths w = 0 := by
  apply inactive_meanCredit
  intro s
  rw [unchanged_prefix tick s w z xs later]

end

end NERVA.Dynamics.WriteWindows
