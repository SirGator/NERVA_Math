import Mathlib

/-!
# Finite-time progress under uniform Lyapunov decrease

Sources / inspiration: MATHLIB, ZENKE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Mathematics.LyapunovDecrease

def DecreasesUntil (v : ℕ → ℝ) (ε : ℝ) (done : ℕ → Prop) : Prop := ∀ n, ¬ done n → v (n+1) ≤ v n-ε
theorem uniform_decrease_bound (v : ℕ → ℝ) (ε : ℝ) (done : ℕ → Prop) (h : DecreasesUntil v ε done) (n : ℕ) (hn : ∀ i < n, ¬ done i) : v n ≤ v 0-n*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun i hi => hn i (by omega))
    have hs := h n (hn n (by omega))
    push_cast; linarith
theorem progress_required (v : ℕ → ℝ) (ε : ℝ) (done : ℕ → Prop) (h : DecreasesUntil v ε done) (n : ℕ) (hn : v 0 < n*ε) (hv : 0 ≤ v n) : ∃ i < n, done i := by
  by_contra hc; push_neg at hc; linarith [uniform_decrease_bound v ε done h n hc]
def LyapunovCertificateTarget (step : S → S) (v : S → ℝ) (goal : S → Prop) (ε : ℝ) : Prop := 0 < ε ∧ (∀ s, 0 ≤ v s) ∧ ∀ s, ¬ goal s → v (step s) ≤ v s-ε

end Knowledge.Mathematics.LyapunovDecrease
