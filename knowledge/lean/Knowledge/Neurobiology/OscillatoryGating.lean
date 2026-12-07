import Mathlib

/-!
# Periodic gates and timing dependent transmission

Sources / inspiration: MATHLIB, OSCILLATIONS.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.OscillatoryGating

noncomputable section

def gate (period width t : ℕ) : Prop := t % period < width
theorem periodic (p w t : ℕ) : gate p w (t+p) ↔ gate p w t := by simp [gate,Nat.add_mod]
theorem closed_zero_width (p t : ℕ) : ¬ gate p 0 t := by simp [gate]
theorem always_open (p w t : ℕ) (hp : 0<p) (hw : p≤w) : gate p w t := by exact lt_of_lt_of_le (Nat.mod_lt t hp) hw
def arrival (t delay : ℕ) : ℕ := t+delay
theorem delay_cycle_invariant (p w t d : ℕ) : gate p w (arrival t (d+p)) ↔ gate p w (arrival t d) := by simpa [arrival,Nat.add_assoc] using periodic p w (t+d)

end

end Knowledge.Neurobiology.OscillatoryGating
