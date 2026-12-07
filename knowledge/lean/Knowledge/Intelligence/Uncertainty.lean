import Mathlib

/-!
# Decision ambiguity, confidence and selective action

Sources / inspiration: CHOLLET, HOT.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Intelligence.Uncertainty

def compatible (obs : H → O) (o : O) : Set H := {h | obs h = o}
def Certain (obs : H → O) (t : H → Y) (o : O) (y : Y) : Prop := (compatible obs o).Nonempty ∧ ∀ h ∈ compatible obs o, t h = y
def Ambiguous (obs : H → O) (t : H → Y) (o : O) : Prop := ∃ a b, a ∈ compatible obs o ∧ b ∈ compatible obs o ∧ t a ≠ t b
def SoundAnswer (obs : H → O) (t : H → Y) (answer : O → Option Y) : Prop := ∀ h y, answer (obs h) = some y → t h = y

theorem certainty_unique (obs : H → O) (t : H → Y) (o : O) (a b : Y) (ha : Certain obs t o a) (hb : Certain obs t o b) : a = b := by obtain ⟨h,hh⟩ := ha.1; exact (ha.2 h hh).symm.trans (hb.2 h hh)
theorem sound_answer_on_collision (obs : H → O) (t : H → Y) (f : O → Option Y) (h : SoundAnswer obs t f) (a b : H) (ho : obs a = obs b) (ht : t a ≠ t b) : f (obs a) = none := by
  cases he : f (obs a) with
  | none => rfl
  | some y => exfalso; apply ht; exact (h a y he).trans (h b y (by rwa [← ho])).symm
theorem abstain_sound (obs : H → O) (t : H → Y) : SoundAnswer obs t (fun _ => none) := by intro h y hy; simp at hy
def NontrivialSoundPolicyTarget (obs : H → O) (t : H → Y) (f : O → Option Y) : Prop := SoundAnswer obs t f ∧ ∃ o y, f o = some y

end Knowledge.Intelligence.Uncertainty
