import Mathlib

/-!
# Structural graphs versus functional causal graphs

Sources / inspiration: EFFECTOME, CONNECTOME, MATHLIB.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.ComputerScience.Networks

def Edge (G : I → I → Prop) (i j : I) : Prop := G i j

def Reach (G : I → I → Prop) : I → I → Prop := Relation.ReflTransGen G

def OutDegree [Fintype I] (G : I → I → Bool) (i : I) : ℕ := (Finset.univ.filter (fun j => G i j = true)).card

def InDegree [Fintype I] (G : I → I → Bool) (j : I) : ℕ := (Finset.univ.filter (fun i => G i j = true)).card

def EdgeCount [Fintype I] (G : I → I → Bool) : ℕ := ∑ i, OutDegree G i

def SameOn (A : Set I) (x y : I → V) : Prop := ∀ i ∈ A, x i = y i

def GraphLocal (G : I → I → Prop) (f : (I → V) → I → V) : Prop :=
  ∀ x y i, (∀ j, G j i → x j = y j) → f x i = f y i

def HasDirectedCycle (G : I → I → Prop) : Prop := ∃ i, Relation.TransGen G i i

def IsolatedPartition (G : I → I → Prop) (A : Set I) : Prop := ∀ i j, G i j → (i ∈ A ↔ j ∈ A)

theorem partition_one_step (G : I → I → Prop) (A : Set I) (f : (I → V) → I → V)
    (h : GraphLocal G f) (hp : IsolatedPartition G A) (x y : I → V) (hs : SameOn A x y) :
    SameOn A (f x) (f y) := by
  intro i hi; apply h x y i; intro j hj; exact hs j ((hp j i hj).mpr hi)

theorem graph_local_no_inputs_constant (G : I → I → Prop) (f : (I → V) → I → V) (h : GraphLocal G f)
    (i : I) (hn : ∀ j, ¬ G j i) (x y : I → V) : f x i = f y i := by
  apply h x y i; intro j hj; exact False.elim (hn j hj)

def EffectiveEdge (f : (I → V) → I → V) (i j : I) : Prop :=
  ∃ x y, (∀ k, k ≠ i → x k = y k) ∧ f x j ≠ f y j

theorem effective_edge_requires_structural_edge (G : I → I → Prop) (f : (I → V) → I → V)
    (h : GraphLocal G f) (i j : I) (he : EffectiveEdge f i j) : G i j := by
  classical
  by_contra hn
  obtain ⟨x,y,hxy,hd⟩ := he
  apply hd; apply h x y j; intro k hk; apply hxy k; intro eq; subst k; exact hn hk

def SparseBudget [Fintype I] (G : I → I → Bool) (b : ℕ) : Prop := ∀ i, OutDegree G i ≤ b

def FinitePropagationClaim (G : I → I → Prop) (f : (I → V) → I → V) : Prop :=
  GraphLocal G f → ∀ i j, EffectiveEdge f i j → G i j

end Knowledge.ComputerScience.Networks
