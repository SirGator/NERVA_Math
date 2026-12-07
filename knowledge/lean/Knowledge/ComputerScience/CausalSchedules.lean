import Mathlib

/-!
# Event order, commutation and noncommutation

Sources / inspiration: MATHLIB, NERVA-CORE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.ComputerScience.CausalSchedules

variable {S : Type*}
def Commute (a b : S → S) : Prop := ∀ s, a (b s) = b (a s)
def Invariant (P : S → Prop) (a : S → S) : Prop := ∀ s, P s → P (a s)
theorem commute_symm (a b : S → S) (h : Commute a b) : Commute b a := fun s => (h s).symm
theorem commute_identity (a : S → S) : Commute a id := fun _ => rfl
theorem commute_observable (a b : S → S) (h : Commute a b) (o : S → Y) (s : S) : o (a (b s)) = o (b (a s)) := congrArg o (h s)
theorem composite_invariant (P : S → Prop) (a b : S → S) (ha : Invariant P a) (hb : Invariant P b) : Invariant P (a ∘ b) := fun s hs => ha (b s) (hb s hs)
theorem order_counterexample : ¬ Commute (fun x : ℕ => x+1) (fun x => 2*x) := by intro h; have h0 := h 0; norm_num at h0
def SchedulerIndependenceTarget (events : E → S → S) : Prop := ∀ a b, Commute (events a) (events b)

end Knowledge.ComputerScience.CausalSchedules
