module

public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

@[expose] public section

/-! Fixed-window motor arbitration. Counts have already been thresholded.
These results apply to the observed pulses in one window. Changes in
the decoded action may change later sensory inputs and pulses. -/

namespace Research.ActionChoice.DesktopArbitration

variable {Channel : Type*}

def beats (count first : Channel → ℕ) (winner other : Channel) : Prop :=
  count other < count winner ∨ (count other = count winner ∧ first winner < first other)

/-- Exact ties abstain, and a silent channel is never selected. -/
def selected (group : Finset Channel) (count first : Channel → ℕ) (candidate : Channel) : Prop :=
  candidate ∈ group ∧ 0 < count candidate ∧
    ∀ other ∈ group, other ≠ candidate → beats count first candidate other

theorem selected_unique {group : Finset Channel} {count first : Channel → ℕ}
    {left right : Channel} (a : selected group count first left)
    (b : selected group count first right) : left = right := by
  by_contra different
  have forward := a.2.2 right b.1 (Ne.symm different)
  have backward := b.2.2 left a.1 different
  unfold beats at forward backward
  omega

/-- Cross-device competition blocks a selected channel exactly when a
channel on the other device is not strictly worse. -/
theorem selected_union_iff [DecidableEq Channel] {own other : Finset Channel}
    (separate : Disjoint own other) {count first : Channel → ℕ} {candidate : Channel}
    (member : candidate ∈ own) :
    selected (own ∪ other) count first candidate ↔
      selected own count first candidate ∧ ∀ rival ∈ other, beats count first candidate rival := by
  constructor
  · intro h
    refine ⟨⟨member, h.2.1, ?_⟩, ?_⟩
    · exact fun rival hr different => h.2.2 rival (Finset.mem_union_left _ hr) different
    · intro rival hr
      have different : rival ≠ candidate := by
        rintro rfl
        exact (Finset.disjoint_left.mp separate) member hr
      exact h.2.2 rival (Finset.mem_union_right _ hr) different
  · rintro ⟨h, across⟩
    refine ⟨Finset.mem_union_left _ member, h.2.1, ?_⟩
    intro rival hr different
    rcases Finset.mem_union.mp hr with localMember | rivalMember
    · exact h.2.2 rival localMember different
    · exact across rival rivalMember

end Research.ActionChoice.DesktopArbitration
