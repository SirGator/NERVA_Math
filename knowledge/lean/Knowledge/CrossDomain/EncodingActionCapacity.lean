import Mathlib
import Knowledge.ComputerScience.PrefixCodeBudget
import Knowledge.Foundations.Locality

/-!
# Capacity limits of exact action selection under finite observations

Sources / inspiration: MATHLIB, SHANNON, NERVA-COUPLING.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.CrossDomain.EncodingActionCapacity

noncomputable section

open Knowledge.ComputerScience.PrefixCodeBudget
open Knowledge.Foundations.Locality
theorem exact_identity_requires_capacity [Fintype S] [Fintype O] (enc : S → O) (h : FactorsThrough enc (id : S → S)) : Fintype.card S≤Fintype.card O := by
  obtain ⟨d,hd⟩ := h; exact finite_encoding_bound enc d hd
theorem exact_identity_impossible_small_code [Fintype S] [Fintype O] (enc : S → O) (h : Fintype.card O<Fintype.card S) : ¬FactorsThrough enc (id : S → S) := by
  intro hf; exact (not_le_of_gt h) (exact_identity_requires_capacity enc hf)

end

end Knowledge.CrossDomain.EncodingActionCapacity
