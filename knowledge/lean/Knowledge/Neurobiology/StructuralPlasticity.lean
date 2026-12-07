import Mathlib

/-!
# Edge budgets, pruning and activity-dependent topology

Sources / inspiration: NERVA-DEFERRED, NERVA-CORE, CONNECTOME.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.StructuralPlasticity

def grow [DecidableEq E] (g : Finset E) (e : E) : Finset E := insert e g
def prune [DecidableEq E] (g : Finset E) (e : E) : Finset E := g.erase e
def Budgeted (g : Finset E) (B : ℕ) : Prop := g.card ≤ B
def canGrow [DecidableEq E] (g : Finset E) (e : E) (B : ℕ) : Prop := e ∈ g ∨ g.card < B
def PersistentEdge (g : ℕ → Finset E) (e : E) (n : ℕ) : Prop := ∀ k ≥ n, e ∈ g k

theorem growth_retains [DecidableEq E] (g : Finset E) (e : E) : g ⊆ grow g e := by intro x hx; exact Finset.mem_insert_of_mem hx
theorem prune_removes [DecidableEq E] (g : Finset E) (e : E) : e ∉ prune g e := by simp [prune]
theorem pruning_subset [DecidableEq E] (g : Finset E) (e : E) : prune g e ⊆ g := Finset.erase_subset _ _
theorem pruning_budget [DecidableEq E] (g : Finset E) (e : E) (B : ℕ) (h : Budgeted g B) : Budgeted (prune g e) B := le_trans (Finset.card_le_card (pruning_subset g e)) h
theorem growth_existing [DecidableEq E] (g : Finset E) (e : E) (h : e ∈ g) : grow g e = g := by simp [grow,h]
theorem growth_new_card [DecidableEq E] (g : Finset E) (e : E) (h : e ∉ g) : (grow g e).card = g.card+1 := by simp [grow,h]
theorem growth_budget [DecidableEq E] (g : Finset E) (e : E) (B : ℕ) (hb : Budgeted g B) (h : canGrow g e B) : Budgeted (grow g e) B := by
  by_cases he : e ∈ g
  · rwa [growth_existing g e he]
  · rw [Budgeted,growth_new_card g e he]; exact Nat.succ_le_of_lt (h.resolve_left he)
def StructuralSelectionProblem (score : Finset E → ℝ) (a b : Finset E) (δ : ℝ) : Prop := score a+δ ≤ score b

end Knowledge.Neurobiology.StructuralPlasticity
