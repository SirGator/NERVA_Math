import Research.ActionChoice.BoundedRecovery

open Research.ActionChoice.BoundedRecovery

example : choose 4 (afterMisses 4 .a 4) (some .a) = (some .b, initial) := by
  decide

example : step 4 ⟨some .b, 4⟩ (some .b) true = (some .a, ⟨some .a, 0⟩) := by
  decide

example : step 4 ⟨some .a, 4⟩ none false = (none, ⟨some .a, 0⟩) := by
  decide

example : step 4 ⟨some .a, 4⟩ (some .b) false = (some .b, ⟨some .a, 0⟩) := by
  decide
