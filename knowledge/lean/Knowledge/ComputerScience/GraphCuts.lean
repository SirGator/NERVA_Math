import Mathlib

/-!
# Graph cuts and directed paths

Sources / inspiration: MATHLIB, CONNECTOME, EFFECTOME.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.ComputerScience.GraphCuts

variable {V : Type*}
inductive Path (edge : V → V → Prop) : V → V → Prop where
 | refl (a : V) : Path edge a a
 | step {a b c : V} : Path edge a b → edge b c → Path edge a c
def ClosedCut (edge : V → V → Prop) (side : V → Prop) : Prop := ∀ a b, side a → edge a b → side b
theorem path_stays (edge : V → V → Prop) (side : V → Prop) (hc : ClosedCut edge side) {a b : V} (hp : Path edge a b) (ha : side a) : side b := by
  induction hp with
  | refl => exact ha
  | step hpath hstep ih => exact hc _ _ (ih ha) hstep
theorem disconnected_by_cut (edge : V → V → Prop) (side : V → Prop) (hc : ClosedCut edge side) (a b : V) (ha : side a) (hb : ¬ side b) : ¬ Path edge a b := fun hp => hb (path_stays edge side hc hp ha)
def EdgeSubgraph (e f : V → V → Prop) : Prop := ∀ a b, e a b → f a b
theorem path_monotone (e f : V → V → Prop) (h : EdgeSubgraph e f) {a b : V} (hp : Path e a b) : Path f a b := by
  induction hp with | refl a => exact .refl a | step _ hs ih => exact .step ih (h _ _ hs)
def EffectiveReachabilityTarget (structural effective : V → V → Prop) : Prop := ∀ a b, Path structural a b → Path effective a b

end Knowledge.ComputerScience.GraphCuts
