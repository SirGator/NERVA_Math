import Mathlib

/-!
# Information acquisition by choosing a distinguishing probe

Sources / inspiration: MATHLIB, ANGLUIN.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Intelligence.ActiveIdentification

noncomputable section

def resolves (obs : H → A → O) (a : A) (h k : H) : Prop := obs h a≠obs k a
def PassiveAmbiguity (obs : H → A → O) (a : A) (h k : H) : Prop := h≠k ∧ obs h a=obs k a
theorem passive_probe_not_resolving (o : H → A → O) (a : A) (h k : H) (ha : PassiveAmbiguity o a h k) : ¬ resolves o a h k := by exact fun hr => hr ha.2
theorem active_probe_possible (o : H → A → O) (h k : H) (hd : h≠k) (hi : Function.Injective (fun h => fun a => o h a)) : ∃ a, resolves o a h k := by
  classical
  by_contra hn; apply hd; apply hi; funext a; by_contra he; exact hn ⟨a,he⟩

end

end Knowledge.Intelligence.ActiveIdentification
