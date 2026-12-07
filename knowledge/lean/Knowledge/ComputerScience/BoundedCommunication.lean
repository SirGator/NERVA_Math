import Mathlib

/-!
# Message alphabets and distinguishable decisions

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.ComputerScience.BoundedCommunication

variable {S M A : Type*}
def Protocol (encode : S → M) (decode : M → A) (target : S → A) : Prop := ∀ s, decode (encode s) = target s
theorem identical_message (encode : S → M) (decode : M → A) (target : S → A) (h : Protocol encode decode target) (a b : S) (he : encode a = encode b) : target a = target b := by rw [← h a, ← h b, he]
theorem injective_encoding_required (encode : S → M) (decode : M → A) (target : S → A) (h : Protocol encode decode target) (ht : Function.Injective target) : Function.Injective encode := fun _ _ he => ht (identical_message encode decode target h _ _ he)
theorem alphabet_lower_bound [Fintype S] [Fintype M] (encode : S → M) (decode : M → A) (target : S → A) (h : Protocol encode decode target) (ht : Function.Injective target) : Fintype.card S ≤ Fintype.card M := Fintype.card_le_of_injective encode (injective_encoding_required encode decode target h ht)
def CommunicationTarget (target : S → A) : Prop := ∃ (encode : S → M) (decode : M → A), Protocol encode decode target
def ChannelNoiseTarget (encode : S → M) (decode : M → A) (target : S → A) (noise : M → M → Prop) : Prop := ∀ s m, noise (encode s) m → decode m = target s

end Knowledge.ComputerScience.BoundedCommunication
