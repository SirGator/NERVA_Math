import Mathlib
import Knowledge.Foundations.Systems

/-!
# Automata, simulation, finite memory and online tasks

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.ComputerScience.Automata

open Knowledge.Foundations.Systems

def Accepts (sys : System S U Bool) (xs : List U) : Prop := sys.readout (run sys xs) = true

def Recognizes (sys : System S U Bool) (language : Set (List U)) : Prop := ∀ xs, Accepts sys xs ↔ xs ∈ language

def RightEquivalent (language : Set (List U)) (xs ys : List U) : Prop := ∀ zs, (xs ++ zs ∈ language) ↔ (ys ++ zs ∈ language)

def Simulates (a : System S U Y) (b : System T U Y) (map : S → T) : Prop :=
  map a.initial = b.initial ∧ (∀ s u, map (a.step s u) = b.step (map s) u) ∧ (∀ s, a.readout s = b.readout (map s))

theorem equal_state_right_equivalence (sys : System S U Bool) (L : Set (List U))
    (hr : Recognizes sys L) (xs ys : List U) (h : run sys xs = run sys ys) : RightEquivalent L xs ys := by
  intro zs
  rw [← hr (xs ++ zs), ← hr (ys ++ zs)]
  unfold Accepts
  rw [history_collision sys xs ys zs h]

theorem simulation_run (f : S → U → S) (g : T → U → T) (φ : S → T)
    (h : ∀ s u, φ (f s u) = g (φ s) u) (s : S) (xs : List U) :
    φ (runFrom f s xs) = runFrom g (φ s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons u xs ih => simp only [runFrom_cons, ih, h]

theorem simulation_outputs (a : System S U Y) (b : System T U Y) (φ : S → T)
    (h : Simulates a b φ) (xs : List U) : a.readout (run a xs) = b.readout (run b xs) := by
  rw [h.2.2, run, simulation_run a.step b.step φ h.2.1, h.1]
  rfl

def StepBudget (cost : S → U → ℕ) (step : S → U → S) : S → List U → ℕ
  | _, [] => 0
  | s, u::us => cost s u + StepBudget cost step (step s u) us

theorem linear_budget (cost : S → U → ℕ) (step : S → U → S) (b : ℕ) (h : ∀ s u, cost s u ≤ b)
    (s : S) (xs : List U) : StepBudget cost step s xs ≤ b * xs.length := by
  induction xs generalizing s with
  | nil => simp [StepBudget]
  | cons u us ih => simp only [StepBudget, List.length_cons, Nat.mul_succ]; omega

def BoundedMemory (S : Type*) [Fintype S] (bits : ℕ) : Prop := Fintype.card S ≤ 2^bits

def ExactOnlineTask (sys : System S U Y) (target : List U → Y) : Prop := ∀ xs, sys.readout (run sys xs) = target xs

theorem task_collision_impossible (sys : System S U Y) (target : List U → Y) (xs ys : List U)
    (h : run sys xs = run sys ys) (hne : target xs ≠ target ys) : ¬ ExactOnlineTask sys target := by
  intro ht; apply hne; rw [← ht xs, ← ht ys, h]

end Knowledge.ComputerScience.Automata
