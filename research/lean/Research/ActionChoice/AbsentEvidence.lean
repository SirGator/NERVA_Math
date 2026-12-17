module

public import Research.ActionChoice.ArrivalLearning

@[expose] public section

/-! Local evidence for one candidate connection. All counts concern
completed updates. The additive drift omits clipping, soft bounds and
weight-dependent transmission. -/
namespace Research.ActionChoice.AbsentEvidence

open ArrivalLearning

structure Counts where
  confirmed : ℕ
  contradicted : ℕ
  unknown : ℕ

/-- Two mutually exclusive receipt types. No receipt is distinct from
positive evidence for the alternative. -/
def tally (route : Bool) (history : List (Option Bool)) : Counts :=
  ⟨(history.filter (· == some route)).length,
    (history.filter (· == some (!route))).length,
    (history.filter (· == none)).length⟩

theorem partition (route : Bool) (history : List (Option Bool)) :
    (tally route history).confirmed + (tally route history).contradicted +
      (tally route history).unknown = history.length := by
  induction history with
  | nil => simp [tally]
  | cons head rest ih =>
    cases route <;> rcases head with _ | (_ | _) <;> simp [tally] at * <;> omega

/-- With one outcome recorded per eligible interval, n spaced arrivals
commit n-1 decisions on the same connection. No final flush is included. -/
theorem committed_windows (route : Bool) (history : List (Option Bool))
    (window : ℕ) (tick : ℕ → ℕ) (arrivals : ℕ)
    (spaced : ∀ i < arrivals - 1, tick i + window ≤ tick (i + 1))
    (complete : history.length = (eligible window tick arrivals).card) :
    (tally route history).confirmed + (tally route history).contradicted +
      (tally route history).unknown = arrivals - 1 := by
  rw [partition, complete, eligible_of_spaced _ _ _ spaced]

noncomputable section

/-- A reliable contradictory receipt incurs a decrement. -/
def evidence (gain loss : ℝ) (n : Counts) : ℝ :=
  gain * n.confirmed - loss * n.contradicted

/-- Every missing confirmation incurs a decrement. -/
def absence (gain loss : ℝ) (n : Counts) : ℝ :=
  gain * n.confirmed - loss * (n.contradicted + (n.unknown : ℝ))

theorem unknown_invariant (gain loss : ℝ) (n : Counts) (extra : ℕ) :
    evidence gain loss { n with unknown := n.unknown + extra } = evidence gain loss n := rfl

/-- At the history level even an interior block of missing receipts
leaves this additive drift unchanged. Left and right already index commits. -/
theorem insert_missing (gain loss : ℝ) (route : Bool)
    (left right : List (Option Bool)) (extra : ℕ) :
    evidence gain loss (tally route (left ++ List.replicate extra none ++ right)) =
      evidence gain loss (tally route (left ++ right)) := by
  simp [evidence, tally]

theorem penalty_gap (gain loss : ℝ) (n : Counts) :
    evidence gain loss n - absence gain loss n = loss * n.unknown := by
  unfold evidence absence
  ring

/-- Exactly the window of net positive observed credit that missing
confirmations can turn strictly negative. -/
theorem sign_reversal_iff (gain loss : ℝ) (n : Counts) :
    (0 < evidence gain loss n ∧ absence gain loss n < 0) ↔
      (loss * n.contradicted < gain * n.confirmed ∧
        gain * n.confirmed < loss * (n.contradicted + (n.unknown : ℝ))) := by
  simp only [evidence, absence, sub_pos, sub_neg]

/-- Hypothetical completed counts for the short-step site. A physical
24-window block need not have completed all 24 updates on a given edge. -/
theorem six_eighteen :
    evidence 0.030 0.022 ⟨6, 0, 18⟩ = 0.180 ∧
    absence 0.030 0.022 ⟨6, 0, 18⟩ = -0.216 ∧
    0 < evidence 0.030 0.022 ⟨6, 0, 18⟩ ∧
    absence 0.030 0.022 ⟨6, 0, 18⟩ < 0 := by
  norm_num [evidence, absence]

/-- If every one of the 24 opportunities reaches this one contact
and the last remains pending, both signs persist in either final case. -/
theorem one_pending (n : Counts)
    (casesOfLast : n = ⟨5, 0, 18⟩ ∨ n = ⟨6, 0, 17⟩) :
    0 < evidence 0.030 0.022 n ∧ absence 0.030 0.022 n < 0 := by
  rcases casesOfLast with rfl | rfl <;> norm_num [evidence, absence]

/-- Confirming only the observed route can leave both routes above the
same threshold, even though no window jointly confirmed them. -/
theorem alternating_both_ready :
    ∀ route : Bool,
      let n := tally route [some true, some false, some true, some false]
      0.050 ≤ 0.005 + evidence 0.030 0 n ∧
      0.005 + evidence 0.030 0.022 n < 0.050 := by
  intro route
  cases route <;> norm_num [tally, evidence]

end
end Research.ActionChoice.AbsentEvidence
