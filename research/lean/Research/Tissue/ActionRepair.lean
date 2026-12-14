import Research.Tissue.Continuity

/-! A pending motor copy and a visible result are separate observations.
Retrying suffices for an omitted character in an empty input line.
A substitution also needs a way to remove the erroneous prefix. -/
namespace Research.Tissue

inductive TerminalEdit (Key : Type*) where
  | appendKey : Key → TerminalEdit Key
  | eraseLast : TerminalEdit Key

def editLine {Key : Type*} (line : List Key) : TerminalEdit Key → List Key
  | .appendKey key => line ++ [key]
  | .eraseLast => line.dropLast

theorem retry_repairs_omission {Key : Type*} (expected : Key) :
    editLine [] (.appendKey expected) = [expected] := rfl

theorem erase_then_retry_repairs_substitution {Key : Type*} (wrong expected : Key) :
    editLine (editLine [wrong] .eraseLast) (.appendKey expected) = [expected] := by
  simp [editLine]

section EditTrace

variable {Key : Type*}

theorem append_only_preserves_prefix (edits : List (TerminalEdit Key)) (line : List Key)
    (noErase : TerminalEdit.eraseLast ∉ edits) :
    ∃ tail, edits.foldl editLine line = line ++ tail := by
  induction edits generalizing line with
  | nil => exact ⟨[], by simp⟩
  | cons step rest ih =>
      have noEraseLater : TerminalEdit.eraseLast ∉ rest := by
        intro h
        exact noErase (List.mem_cons_of_mem _ h)
      cases step with
      | eraseLast => exact (noErase (by simp)).elim
      | appendKey key =>
          obtain ⟨tail, hTail⟩ := ih (line ++ [key]) noEraseLater
          exact ⟨key :: tail, by simpa [List.foldl_cons, editLine, List.append_assoc] using hTail⟩

/-- This necessity applies before submission, with append and backspace as
the available line edits. Clearing the line by another action would change
the model. -/
theorem substitution_requires_erasure {wrong expected : Key} (different : wrong ≠ expected)
    (edits : List (TerminalEdit Key))
    (corrected : edits.foldl editLine [wrong] = [expected]) :
    TerminalEdit.eraseLast ∈ edits := by
  by_contra absent
  obtain ⟨tail, kept⟩ := append_only_preserves_prefix edits [wrong] absent
  have samePrefix : [expected] = wrong :: tail := corrected.symm.trans kept
  exact different (List.cons.inj samePrefix).1.symm

end EditTrace

/-- Equal complete observations force the same next action in a fixed
deterministic controller, even when the underlying deliveries differ. -/
theorem equal_copy_and_pixels_equal_decision {State Copy Pixels Action : Type*}
    (decideNext : State → Copy → Pixels → Action)
    {stateA stateB : State} {copyA copyB : Copy} {pixelsA pixelsB : Pixels}
    (sameState : stateA = stateB) (sameCopy : copyA = copyB) (samePixels : pixelsA = pixelsB) :
    decideNext stateA copyA pixelsA = decideNext stateB copyB pixelsB := by
  rw [sameState, sameCopy, samePixels]

end Research.Tissue
