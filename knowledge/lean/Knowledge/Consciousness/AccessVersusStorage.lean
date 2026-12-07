import Mathlib

/-!
# Global accessibility differs from mere stored information

Sources / inspiration: MATHLIB, GNWT, MEMTRACE.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Consciousness.AccessVersusStorage

noncomputable section

def Stored (encode : C → S) : Prop := Function.Injective encode
def Accessible (encode : C → S) (read : S → R) : Prop := ∃ decode : R → C, ∀ c, decode (read (encode c))=c
theorem accessible_implies_stored (e : C → S) (r : S → R) (h : Accessible e r) : Stored e := by
  obtain ⟨d,hd⟩ := h; intro a b he; rw [← hd a,← hd b,he]
theorem stored_not_accessible : Stored (id : Bool → Bool) ∧ ¬ Accessible (id : Bool → Bool) (fun _ => ()) := by
  constructor
  · intro a b h; exact h
  · rintro ⟨d,hd⟩; have h := (hd true).symm.trans (hd false); cases h

end

end Knowledge.Consciousness.AccessVersusStorage
