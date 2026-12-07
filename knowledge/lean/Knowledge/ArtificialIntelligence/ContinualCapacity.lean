import Mathlib

/-!
# Finite task sequences, resource budgets and forgetting

Sources / inspiration: PLASTICITY, CLS, MATHLIB.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ArtificialIntelligence.ContinualCapacity

def RetainsAll (score : S → T → ℝ) (s : S) (tasks : Set T) (θ : ℝ) : Prop := ∀ t ∈ tasks, θ ≤ score s t
def AcquisitionOn (score : S → T → ℝ) (a b : S) (task : T) (δ : ℝ) : Prop := score a task+δ ≤ score b task
def SequentialRetention (score : S → T → ℝ) (states : ℕ → S) (tasks : ℕ → T) (θ : ℝ) : Prop := ∀ n k, k ≤ n → θ ≤ score (states n) (tasks k)
def ForgettingAmount (score : S → T → ℝ) (a b : S) (t : T) : ℝ := max 0 (score a t-score b t)
def StableTask (score : S → T → ℝ) (states : ℕ → S) (t : T) (θ : ℝ) : Prop := ∀ n, θ ≤ score (states n) t

theorem retention_subset (score : S → T → ℝ) (s : S) (a b : Set T) (θ : ℝ) (h : a ⊆ b) (hb : RetainsAll score s b θ) : RetainsAll score s a θ := by intro t ht; exact hb t (h ht)
theorem retention_union (score : S → T → ℝ) (s : S) (a b : Set T) (θ : ℝ) (ha : RetainsAll score s a θ) (hb : RetainsAll score s b θ) : RetainsAll score s (a ∪ b) θ := by intro t ht; rcases ht with h|h; exact ha t h; exact hb t h
theorem positive_acquisition_changes_state (score : S → T → ℝ) (a b : S) (t : T) (δ : ℝ) (hd : 0 < δ) (h : AcquisitionOn score a b t δ) : a ≠ b := by intro he; subst b; unfold AcquisitionOn at h; linarith
theorem forgetting_nonnegative (score : S → T → ℝ) (a b : S) (t : T) : 0 ≤ ForgettingAmount score a b t := le_max_left _ _
theorem improvement_zero_forgetting (score : S → T → ℝ) (a b : S) (t : T) (h : score a t ≤ score b t) : ForgettingAmount score a b t = 0 := by simp [ForgettingAmount, max_eq_left (sub_nonpos.mpr h)]
theorem retention_at_acquisition (score : S → T → ℝ) (s : ℕ → S) (t : ℕ → T) (θ : ℝ) (h : SequentialRetention score s t θ) (n : ℕ) : θ ≤ score (s n) (t n) := h n n le_rfl
def BoundedContinualCapacityProblem (score : S → T → ℝ) (tasks : ℕ → T) (θ : ℝ) : Prop := ∃ states, SequentialRetention score states tasks θ

end Knowledge.ArtificialIntelligence.ContinualCapacity
