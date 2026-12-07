import Mathlib

/-!
# Feedforward excitation followed by delayed inhibition

Sources / inspiration: MATHLIB, INHIBITION.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.FeedforwardInhibitoryWindow

noncomputable section

def net (e i : ℝ) (delay t : ℕ) := e-(if delay≤t then i else 0)
theorem before_inhibition (e i : ℝ) (d t : ℕ) (h : t<d) : net e i d t=e := by simp [net,not_le.mpr h]
theorem after_inhibition (e i : ℝ) (d t : ℕ) (h : d≤t) : net e i d t=e-i := by simp [net,h]
theorem transient_detection (e i θ : ℝ) (d t s : ℕ) (ht : t<d) (hs : d ≤ s) (he : θ≤e) (hi : e-i<θ) : θ≤net e i d t ∧ net e i d s<θ := by rw [before_inhibition e i d t ht,after_inhibition e i d s hs]; exact ⟨he,hi⟩

end

end Knowledge.Neurobiology.FeedforwardInhibitoryWindow
