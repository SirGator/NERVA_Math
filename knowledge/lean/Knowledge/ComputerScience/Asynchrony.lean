import Mathlib

/-!
# Commuting local events and schedule sensitivity

Sources / inspiration: MATHLIB, NERVA-CORE.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ComputerScience.Asynchrony

def Commutes (f g : S → S) : Prop := ∀ s, f (g s)=g (f s)
def execute (event : E → S → S) : S → List E → S
  | s,[] => s
  | s,e::es => execute event (event e s) es
def IndependentPair (event : E → S → S) (a b : E) : Prop := Commutes (event a) (event b)
def ScheduleSensitive (event : E → S → S) (a b : E) : Prop := ∃ s, execute event s [a,b] ≠ execute event s [b,a]
theorem commute_symm (f g : S → S) (h : Commutes f g) : Commutes g f := by intro s; exact (h s).symm
theorem adjacent_swap (event : E → S → S) (a b : E) (h : IndependentPair event a b) (s : S) (tail : List E) : execute event s (a::b::tail) = execute event s (b::a::tail) := by simp only [execute]; rw [h]
theorem independence_no_sensitivity (event : E → S → S) (a b : E) (h : IndependentPair event a b) : ¬ ScheduleSensitive event a b := by rintro ⟨s,hs⟩; exact hs (adjacent_swap event a b h s [])
theorem disjoint_pair_updates (f : A → A) (g : B → B) : Commutes (fun p : A × B => (f p.1,p.2)) (fun p => (p.1,g p.2)) := by intro p; rfl
def ScheduleInvariantTarget (event : E → S → S) : Prop := ∀ a b, IndependentPair event a b

end Knowledge.ComputerScience.Asynchrony
