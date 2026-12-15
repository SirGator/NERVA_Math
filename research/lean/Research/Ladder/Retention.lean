module

public import Research.Ladder.Exclusivity

@[expose] public section

/-! LR-0080. The ordered history contains only subsequent observations.
An intermediate loss excludes the ID even if the same feature reappears. -/
namespace Research.Ladder.Retention

open Exclusivity

def follow (pool : Finset ℕ) (i : ℕ) (start : Features) (history : List Trial) :=
  history.foldl (fun x p => x ∩ robust pool p i) start

theorem follow_iff (pool : Finset ℕ) (i x : ℕ) (start : Features) (history : List Trial) :
    x ∈ follow pool i start history ↔ x ∈ start ∧ ∀ p ∈ history, x ∈ robust pool p i := by
  induction history generalizing start with
  | nil => simp [follow]
  | cons h t ih =>
    change x ∈ follow pool i (start ∩ robust pool h i) t ↔ _
    rw [ih]
    simp [and_assoc]

theorem extension (pool : Finset ℕ) (i : ℕ) (start : Features) (past future : List Trial) :
    follow pool i start (past ++ future) ⊆ follow pool i start past := by
  intro x hx
  obtain ⟨ok,through⟩ := (follow_iff ..).mp hx
  exact (follow_iff ..).mpr ⟨ok,fun p hp => through p (List.mem_append_left _ hp)⟩

theorem next_probe (pool : Finset ℕ) (i : ℕ) (start : Features) (past : List Trial) (p : Trial) :
    follow pool i start (past ++ [p]) = follow pool i start past ∩ robust pool p i := by
  simp [follow]

theorem loss_balance (pool : Finset ℕ) (i : ℕ) (start : Features) (past : List Trial) (p : Trial) :
    (follow pool i start (past ++ [p])).card +
      (follow pool i start past \ robust pool p i).card = (follow pool i start past).card := by
  rw [next_probe,Finset.card_sdiff,Finset.inter_comm]
  have h := Finset.card_le_card (Finset.inter_subset_right
    (s₁:=robust pool p i) (s₂:=follow pool i start past))
  omega

theorem interrupted :
    ∃ (start : Features) (mid last : Trial),
      (follow {0,1} 0 start [last]).Nonempty ∧ follow {0,1} 0 start [mid,last] = ∅ := by
  let r : Responses := fun i => if i = 0 then {0} else ∅
  exact ⟨{0},⟨fun _ => ∅,fun _ => ∅⟩,⟨r,r⟩,by unfold r; decide⟩

/-- A nonempty task set avoids vacuous success at difficulty zero. -/
def passes (required : Finset ℕ) (observed : Responses) : Prop :=
  required.Nonempty ∧ ∀ i ∈ required, (observed i).Nonempty

theorem earlier_level {a b : Finset ℕ} (ha : a.Nonempty) (sub : a ⊆ b)
    {early late : Responses} (preserve : ∀ i ∈ a, late i ⊆ early i)
    (ok : passes b late) : passes a early :=
  ⟨ha,fun i hi => (ok.2 i (sub hi)).mono (preserve i hi)⟩

theorem crossed_prefix {X S : Type*} (update : S → X → S) (s : S)
    (left right : List X) {n : ℕ} (coupled : left.take n = right.take n) :
    (left.take n).foldl update s = (right.take n).foldl update s := by rw [coupled]

theorem finite_horizon (n : ℕ) :
    ∃ x y : ℕ → Features, (∀ t ≤ n, x t = y t ∧ (x t).Nonempty) ∧
      (∀ t > n, (x t).Nonempty ∧ y t = ∅) := by
  exact ⟨fun _ => {0},fun t => if t ≤ n then {0} else ∅,
    fun _ h => by simp [h],fun _ h => by simp [not_le.mpr h]⟩

end Research.Ladder.Retention
