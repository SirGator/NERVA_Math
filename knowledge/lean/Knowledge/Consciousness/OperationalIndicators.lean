import Mathlib

/-!
# Operational proxies and limits of indicator inference

Sources / inspiration: PCI, AI-CONSCIOUSNESS, COGITATE.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Consciousness.OperationalIndicators

def IndicatorSufficient (indicator : S → Y) (target : S → Prop) : Prop := ∀ a b, indicator a = indicator b → (target a ↔ target b)
def classifierSound (indicator : S → Y) (target : S → Prop) (f : Y → Prop) : Prop := ∀ s, f (indicator s) ↔ target s
def IndicatorAgreement (a b : S → Prop) : Prop := ∀ s, a s ↔ b s
def PerturbationalDiversity (response : I → O) (k : ℕ) [Fintype I] [DecidableEq O] : Prop := k ≤ (Finset.univ.image response).card

theorem classifier_requires_sufficiency (indicator : S → Y) (target : S → Prop) (f : Y → Prop) (h : classifierSound indicator target f) : IndicatorSufficient indicator target := by intro a b he; rw [← h a,← h b,he]
theorem proxy_collision_impossible (indicator : S → Y) (target : S → Prop) (a b : S) (he : indicator a = indicator b) (ha : target a) (hb : ¬ target b) : ¬ ∃ f, classifierSound indicator target f := by rintro ⟨f,h⟩; exact hb ((classifier_requires_sufficiency indicator target f h a b he).mp ha)
theorem agreement_trans (a b c : S → Prop) (h : IndicatorAgreement a b) (g : IndicatorAgreement b c) : IndicatorAgreement a c := by intro s; exact (h s).trans (g s)
def PhenomenalBridgeProblem (indicator : S → Y) (phenomenal : S → Prop) : Prop := ∃ f, classifierSound indicator phenomenal f

end Knowledge.Consciousness.OperationalIndicators
