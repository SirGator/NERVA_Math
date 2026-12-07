import Mathlib

/-!
# Separation of stored information from native behavioral access

Sources / inspiration: MATHLIB, NERVA-DEFERRED, NERVA-FRAME.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.CrossDomain.NativeReadout

def Decodable (state : H → S) (target : H → Y) : Prop := ∃ d : S → Y, ∀ h, d (state h)=target h
def NativeRecall (state : H → S) (native : S → Y) (target : H → Y) : Prop := ∀ h, native (state h)=target h
def NativeBlind (state : H → S) (native : S → Y) : Prop := ∀ a b, native (state a)=native (state b)
theorem native_implies_decodable (s : H → S) (n : S → Y) (t : H → Y) (h : NativeRecall s n t) : Decodable s t := ⟨n,h⟩
theorem blind_blocks_recall (s : H → S) (n : S → Y) (t : H → Y) (h : NativeBlind s n) (a b : H) (hn : t a≠t b) : ¬ NativeRecall s n t := by intro hr; exact hn (by rw [← hr a,← hr b,h a b])
theorem decodability_not_native :
    Decodable (fun x : Bool => x) (fun x => x) ∧
      ¬ NativeRecall (fun x : Bool => x) (fun _ => false) (fun x => x) := by
  constructor
  · exact ⟨id, fun _ => rfl⟩
  · intro h
    exact Bool.noConfusion (h true)
def NativeMemoryRescueTarget (state : H → S) (native before after : S → Y) (target : H → Y) : Prop := Decodable state target ∧ ¬ NativeRecall state before target ∧ NativeRecall state after target

end Knowledge.CrossDomain.NativeReadout
