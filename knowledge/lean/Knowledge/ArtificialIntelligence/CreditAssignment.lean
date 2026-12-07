import Mathlib

/-!
# Temporal credit, ambiguous causes and eligibility

Sources / inspiration: ELIGIBILITY, STDP, NERVA-COUPLING.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ArtificialIntelligence.CreditAssignment

def CreditSufficient (local : H → L) (desired : H → A) : Prop := ∀ a b, local a = local b → desired a = desired b
def CreditRule (local : H → L) (desired : H → A) (f : L → A) : Prop := ∀ h, f (local h) = desired h
def trace (ρ : ℝ) (events : List ℝ) : ℝ := events.foldl (fun x e => ρ*x+e) 0
def DecayOnly (ρ e : ℝ) (n : ℕ) : ℝ := ρ^n*e

theorem rule_requires_credit (local : H → L) (target : H → A) (f : L → A) (h : CreditRule local target f) : CreditSufficient local target := by intro a b he; rw [← h a, ← h b, he]
theorem ambiguous_credit_impossible (local : H → L) (t : H → A) (a b : H) (h : local a = local b) (ht : t a ≠ t b) : ¬ ∃ f, CreditRule local t f := by rintro ⟨f,hf⟩; exact ht (rule_requires_credit local t f hf a b h)
theorem trace_empty (ρ : ℝ) : trace ρ [] = 0 := rfl
theorem trace_two (ρ a b : ℝ) : trace ρ [a,b] = ρ*a+b := by simp [trace]
theorem trace_order_difference (ρ a b : ℝ) : trace ρ [a,b]-trace ρ [b,a] = (ρ-1)*(a-b) := by rw [trace_two,trace_two]; ring
theorem decay_succ (ρ e : ℝ) (n : ℕ) : DecayOnly ρ e (n+1) = ρ*DecayOnly ρ e n := by unfold DecayOnly; rw [pow_succ]; ring
def DelayedCreditTarget (local : H → L) (t : H → A) : Prop := ∃ f, CreditRule local t f

end Knowledge.ArtificialIntelligence.CreditAssignment
