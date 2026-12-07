import Mathlib

/-!
# Consistent local state snapshots and hidden dependencies

Sources / inspiration: MATHLIB, NERVA-CORE.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ComputerScience.DistributedSnapshot

noncomputable section

def snapshot (x : I → S) (observe : I → S → O) : I → O := fun i => observe i (x i)
def Recoverable (observe : I → S → O) : Prop := ∃ decode : I → O → S, ∀ i s, decode i (observe i s)=s
theorem recovery_implies_injective (observe : I → S → O) (h : Recoverable observe) (i : I) : Function.Injective (observe i) := by
  obtain ⟨d,hd⟩ := h; intro x y he; rw [← hd i x,← hd i y,he]
theorem snapshot_collision (x y : I → S) (observe : I → S → O) (h : ∀ i, observe i (x i)=observe i (y i)) : snapshot x observe=snapshot y observe := by funext i; exact h i
theorem exact_snapshot (x y : I → S) (observe : I → S → O) (h : Recoverable observe) (he : snapshot x observe=snapshot y observe) : x=y := by
  funext i; apply recovery_implies_injective observe h i; exact congrFun he i

end

end Knowledge.ComputerScience.DistributedSnapshot
