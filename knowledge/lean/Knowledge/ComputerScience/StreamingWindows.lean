import Mathlib

/-!
# Information loss under fixed trailing windows

Sources / inspiration: MATHLIB, FADING.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ComputerScience.StreamingWindows

noncomputable section

def window (k : ℕ) (xs : List A) : List A := xs.reverse.take k
theorem zero_window (xs : List A) : window 0 xs=[] := by simp [window]
theorem single_suffix (xs : List A) (a : A) : window 1 (xs++[a])=[a] := by simp [window,List.reverse_append]
theorem different_histories_same_window (a b c : A) : window 1 [a,c]=window 1 [b,c] := by simp [window]
def WindowSufficient (k : ℕ) (target : List A → B) : Prop := ∃ f : List A → B, ∀ xs, f (window k xs)=target xs
theorem window_limit (k : ℕ) (target : List A → B) (x y : List A) (he : window k x=window k y) (hd : target x≠target y) : ¬ WindowSufficient k target := by
  rintro ⟨f,h⟩; apply hd; rw [← h x,← h y,he]

end

end Knowledge.ComputerScience.StreamingWindows
