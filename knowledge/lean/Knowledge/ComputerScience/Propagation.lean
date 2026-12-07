import Mathlib

/-!
# Finite causal speed and local network dependence

Sources / inspiration: MATHLIB, CONNECTOME, EFFECTOME.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ComputerScience.Propagation

def DependsOn (step : (I → V) → I → V) (neighborhood : I → Set I) : Prop := ∀ a b i, (∀ j ∈ neighborhood i, a j = b j) → step a i = step b i
def influenceCone (N : I → Set I) : ℕ → I → Set I
  | 0, i => {i}
  | n+1, i => {j | ∃ k ∈ N i, j ∈ influenceCone N n k}
def evolve (f : (I → V) → I → V) : ℕ → (I → V) → I → V
  | 0, s => s
  | n+1, s => f (evolve f n s)
def AgreeOn (a b : I → V) (s : Set I) : Prop := ∀ i ∈ s, a i = b i

theorem cone_zero (N : I → Set I) (i : I) : influenceCone N 0 i = {i} := rfl
theorem cone_locality (f : (I → V) → I → V) (N : I → Set I) (h : DependsOn f N) (n : ℕ) (a b : I → V) (i : I) (hab : AgreeOn a b (influenceCone N n i)) : evolve f n a i = evolve f n b i := by
  induction n generalizing i with
  | zero => exact hab i (by simp [influenceCone])
  | succ n ih =>
    apply h
    intro j hj
    apply ih j
    intro k hk
    exact hab k ⟨j,hj,hk⟩
theorem empty_neighborhood_constant (f : (I → V) → I → V) (N : I → Set I) (h : DependsOn f N) (i : I) (hi : N i = ∅) (a b : I → V) : f a i = f b i := by apply h; simp [hi]
def PerturbationReachable (N : I → Set I) (src dst : I) (n : ℕ) : Prop := src ∈ influenceCone N n dst
def MinimalLatencyTarget (N : I → Set I) (src dst : I) (n : ℕ) : Prop := PerturbationReachable N src dst n ∧ ∀ k < n, ¬ PerturbationReachable N src dst k

end Knowledge.ComputerScience.Propagation
