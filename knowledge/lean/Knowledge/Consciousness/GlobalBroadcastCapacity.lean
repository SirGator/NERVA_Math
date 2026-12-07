import Mathlib

/-!
# Finite exact broadcast capacity and selective access

Sources / inspiration: MATHLIB, GNWT, SHANNON.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Consciousness.GlobalBroadcastCapacity

variable {Content Message : Type*}
def ExactBroadcast (encode : Content → Message) : Prop := ∃ decode : Message → Content, ∀ x, decode (encode x)=x
theorem exact_broadcast_injective (e : Content → Message) (h : ExactBroadcast e) : Function.Injective e := by obtain ⟨d,hd⟩ := h; intro a b he; rw [← hd a,← hd b,he]
theorem broadcast_cardinality [Fintype Content] [Fintype Message] (e : Content → Message) (h : ExactBroadcast e) : Fintype.card Content≤Fintype.card Message := Fintype.card_le_of_injective e (exact_broadcast_injective e h)
theorem insufficient_capacity [Fintype Content] [Fintype Message] (e : Content → Message) (h : Fintype.card Message<Fintype.card Content) : ¬ ExactBroadcast e := by intro he; exact (not_le_of_gt h) (broadcast_cardinality e he)
def SelectiveGlobalAccessTarget {Task : Type*} (encode : Task → Content → Message) (required : Task → Content → Prop) : Prop := ∀ t, ∃ d : Message → Content, ∀ c, required t c → d (encode t c)=c

end Knowledge.Consciousness.GlobalBroadcastCapacity
