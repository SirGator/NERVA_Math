import Mathlib

/-!
# Access, recurrence and perturbation indicators

Sources / inspiration: GNWT, RPT, HOT, PCI, COGITATE.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Consciousness.AccessAndRecurrence

def Accessible (read : I → S → Y) (a b : S) (i : I) : Prop := read i a ≠ read i b

def GloballyAccessible (read : I → S → Y) (a b : S) (modules : Set I) : Prop := ∀ i ∈ modules, Accessible read a b i

def Broadcast [Fintype I] (read : I → S → Y) (a b : S) (budget : ℕ) : Prop := ∃ A : Finset I, budget ≤ A.card ∧ ∀ i ∈ A, Accessible read a b i

def Recurrent (edge : I → I → Prop) : Prop := ∃ i, Relation.TransGen edge i i

def PerturbationResponse (trajectory : S → ℕ → Y) (baseline perturbed : S) (n : ℕ) : Prop := trajectory baseline n ≠ trajectory perturbed n

def PersistentAccess (read : I → S → Y) (a b : ℕ → S) (modules : Set I) (horizon : ℕ) : Prop := ∀ n ≤ horizon, GloballyAccessible read (a n) (b n) modules

theorem same_state_not_accessible (r : I → S → Y) (s : S) (i : I) : ¬ Accessible r s s i := by simp [Accessible]

theorem access_subset (r : I → S → Y) (a b : S) (A B : Set I) (h : A ⊆ B) (hb : GloballyAccessible r a b B) : GloballyAccessible r a b A := by
  intro i hi; exact hb i (h hi)

theorem persistent_implies_initial_access (r : I → S → Y) (a b : ℕ → S) (A : Set I) (n : ℕ) (h : PersistentAccess r a b A n) : GloballyAccessible r (a 0) (b 0) A := h 0 (Nat.zero_le n)

def WorkspaceHypothesis (access : S → Prop) (report : S → Prop) : Prop := ∀ s, access s → report s

def RecurrenceNecessityHypothesis (recurrent conscious : S → Prop) : Prop := ∀ s, conscious s → recurrent s

def HigherOrderHypothesis (selfRepresentation conscious : S → Prop) : Prop := ∀ s, conscious s → selfRepresentation s

def PerturbationalProxyTarget (complexity : S → ℝ) (active inactive : S) : Prop := complexity inactive < complexity active

end Knowledge.Consciousness.AccessAndRecurrence
