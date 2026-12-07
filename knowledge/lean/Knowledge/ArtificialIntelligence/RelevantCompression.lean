import Mathlib

/-!
# Task-relevant compression without full history reconstruction

Sources / inspiration: MATHLIB, BOTTLENECK.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.RelevantCompression

noncomputable section

def Sufficient (encode : X → Z) (target : X → Y) : Prop := ∃ d : Z → Y, ∀ x, d (encode x)=target x
theorem sufficient_collision (e : X → Z) (t : X → Y) (h : Sufficient e t) (x y : X) (he : e x=e y) : t x=t y := by obtain ⟨d,hd⟩ := h; rw [← hd x,← hd y,he]
theorem joint_sufficient (e : X → Z) (a : X → A) (b : X → B) (ha : Sufficient e a) (hb : Sufficient e b) : Sufficient e (fun x => (a x,b x)) := by
  obtain ⟨da,hda⟩ := ha; obtain ⟨db,hdb⟩ := hb; exact ⟨fun z => (da z,db z),by intro x; simp [hda x,hdb x]⟩
theorem task_sufficiency_not_injective : Sufficient (fun x : Bool × Bool => x.1) (fun x => x.1) ∧ ¬ Function.Injective (fun x : Bool × Bool => x.1) := by
  constructor
  · exact ⟨id,by intro x; rfl⟩
  · intro h; have he := h (a := (false,false)) (b := (false,true)) rfl; cases he

end

end Knowledge.ArtificialIntelligence.RelevantCompression
