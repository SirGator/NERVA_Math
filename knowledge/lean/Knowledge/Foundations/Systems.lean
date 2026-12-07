import Mathlib

/-!
# State transitions, histories and invariants

Sources / inspiration: NERVA-FRAME, MATHLIB.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Foundations.Systems

structure System (S U Y : Type*) where
  initial : S
  step : S → U → S
  readout : S → Y

def runFrom (step : S → U → S) (s : S) (xs : List U) : S := xs.foldl step s

def run (sys : System S U Y) (xs : List U) : S := runFrom sys.step sys.initial xs

def Reachable (sys : System S U Y) (s : S) : Prop := ∃ xs, run sys xs = s

def Invariant (sys : System S U Y) (P : S → Prop) : Prop := ∀ s, Reachable sys s → P s

def StepClosed (sys : System S U Y) (P : S → Prop) : Prop := ∀ s u, P s → P (sys.step s u)

def ObservationallyEquivalent (sys : System S U Y) (a b : S) : Prop :=
  ∀ xs, sys.readout (runFrom sys.step a xs) = sys.readout (runFrom sys.step b xs)

def Distinguishable (sys : System S U Y) (a b : S) : Prop := ¬ ObservationallyEquivalent sys a b

theorem runFrom_nil (f : S → U → S) (s : S) : runFrom f s [] = s := rfl

theorem runFrom_cons (f : S → U → S) (s : S) (u : U) (xs : List U) :
    runFrom f s (u :: xs) = runFrom f (f s u) xs := rfl

theorem runFrom_append (f : S → U → S) (s : S) (xs ys : List U) :
    runFrom f s (xs ++ ys) = runFrom f (runFrom f s xs) ys := by
  simp [runFrom, List.foldl_append]

theorem reachable_initial (sys : System S U Y) : Reachable sys sys.initial := ⟨[], rfl⟩

theorem reachable_step (sys : System S U Y) (s : S) (u : U) (h : Reachable sys s) :
    Reachable sys (sys.step s u) := by
  obtain ⟨xs, hx⟩ := h
  refine ⟨xs ++ [u], ?_⟩
  simp [run, runFrom_append, runFrom, run] at hx ⊢
  rw [hx]

theorem run_preserves (f : S → U → S) (P : S → Prop)
    (h : ∀ s u, P s → P (f s u)) (s : S) (hs : P s) (xs : List U) :
    P (runFrom f s xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons u xs ih => exact ih (f s u) (h s u hs)

theorem invariant_induction (sys : System S U Y) (P : S → Prop)
    (h0 : P sys.initial) (hstep : StepClosed sys P) : Invariant sys P := by
  intro s hs
  obtain ⟨xs, rfl⟩ := hs
  exact run_preserves sys.step P hstep sys.initial h0 xs

theorem indistinguishable_same_state (sys : System S U Y) (a : S) :
    ObservationallyEquivalent sys a a := by intro xs; rfl

theorem obs_equiv_symm (sys : System S U Y) (a b : S)
    (h : ObservationallyEquivalent sys a b) : ObservationallyEquivalent sys b a := by
  intro xs; exact (h xs).symm

theorem obs_equiv_trans (sys : System S U Y) (a b c : S)
    (h₁ : ObservationallyEquivalent sys a b) (h₂ : ObservationallyEquivalent sys b c) :
    ObservationallyEquivalent sys a c := by intro xs; exact (h₁ xs).trans (h₂ xs)

theorem history_collision (sys : System S U Y) (xs ys zs : List U)
    (h : run sys xs = run sys ys) : sys.readout (run sys (xs ++ zs)) = sys.readout (run sys (ys ++ zs)) := by
  simp only [run, runFrom_append] at h ⊢
  rw [h]

end Knowledge.Foundations.Systems
