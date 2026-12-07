import Mathlib

/-!
# Queue accounting with explicit capacity and event loss

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ComputerScience.MonotoneEventBuffers

noncomputable section

def backlog (queued arrived served : ℕ) := queued+arrived-served
def kept (capacity queued arrived served : ℕ) := min capacity (backlog queued arrived served)
def dropped (capacity queued arrived served : ℕ) := backlog queued arrived served-capacity
theorem conservation (c q a s : ℕ) : kept c q a s+dropped c q a s=backlog q a s := by unfold kept dropped; omega
theorem bounded (c q a s : ℕ) : kept c q a s≤c := min_le_left _ _
theorem no_drop_iff (c q a s : ℕ) : dropped c q a s=0 ↔ backlog q a s≤c := by unfold dropped; omega

end

end Knowledge.ComputerScience.MonotoneEventBuffers
