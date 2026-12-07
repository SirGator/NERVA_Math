import Mathlib

/-!
# Internal self-observation and limits of introspection

Sources / inspiration: MATHLIB, HOT, AI-CONSCIOUSNESS.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth. No claim that functional self-observation is sufficient for subjective experience.
-/

namespace Knowledge.Consciousness.SelfModelSemantics

def AccurateSelfModel (self : S → M) (decode : M → Y) (actual : S → Y) : Prop := ∀ s, decode (self s)=actual s
def SelfDiscrimination (self : S → M) (a b : S) : Prop := self a≠self b
def MonitorStep (step : S → U → S) (self : S → M) (predict : M → U → M) : Prop := ∀ s u, self (step s u)=predict (self s) u
theorem accurate_requires_discrimination (self : S → M) (decode : M → Y) (actual : S → Y) (h : AccurateSelfModel self decode actual) (a b : S) (hn : actual a≠actual b) : SelfDiscrimination self a b := by intro he; exact hn (by rw [← h a,← h b,he])
theorem same_self_same_prediction (step : S → U → S) (self : S → M) (p : M → U → M) (h : MonitorStep step self p) (a b : S) (he : self a=self b) (u : U) : self (step a u)=self (step b u) := by rw [h,h,he]
def EndogenousSelfMonitoringTarget (self : S → M) (target : S → Y) : Prop := ∃ d : M → Y, AccurateSelfModel self d target

end Knowledge.Consciousness.SelfModelSemantics
