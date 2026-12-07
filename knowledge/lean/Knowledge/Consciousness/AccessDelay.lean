import Mathlib

/-!
# Operational access deadlines and temporal availability

Sources / inspiration: MATHLIB, GNWT.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Consciousness.AccessDelay

noncomputable section

def Available (arrival deadline : ℕ) : Prop := arrival≤deadline
theorem deadline_monotone (a d e : ℕ) (h : Available a d) (he : d≤e) : Available a e := by exact le_trans h he
theorem serial_delays (a b d : ℕ) (h : d<a+b) : ¬Available (a+b) d := by exact not_le_of_gt h
theorem stored_but_unavailable (arrival deadline : ℕ) (stored : Prop) (hs : stored) (h : deadline<arrival) : stored ∧ ¬Available arrival deadline := by exact ⟨hs,not_le_of_gt h⟩

end

end Knowledge.Consciousness.AccessDelay
