import Mathlib
import Knowledge.ComputerScience.MonoidRecognition

/-!
# Distinguishing suffixes require separable recurrent states

Sources / inspiration: MATHLIB, ANGLUIN, LIQUID-STATE.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.CrossDomain.LanguageStateCapacity

noncomputable section

open Knowledge.ComputerScience.MonoidRecognition
theorem word_collision_unlearnable_by_fixed_readout (step : S → A → S) (good : S → Prop) (s : S) (u v w : List A) (he : scan step s u=scan step s v) : ¬(Accepts step good s (u++w) ∧ ¬Accepts step good s (v++w)) := by
  rintro ⟨hu,hv⟩; exact hv ((same_state_same_suffix step good s u v he w).mp hu)
theorem required_states_injective (step : S → A → S) (good : S → Prop) (s : S) (word : I → List A) (h : ∀ i j,i≠j → ∃ w, Accepts step good s (word i++w) ∧ ¬Accepts step good s (word j++w)) : Function.Injective (fun i => scan step s (word i)) := by
  intro i j he; by_contra hn; obtain ⟨w,hi,hj⟩ := h i j hn; exact distinguishing_suffix_separates step good s (word i) (word j) w hi hj he

end

end Knowledge.CrossDomain.LanguageStateCapacity
