module

public import Research.Generalization.PerceptualInvariance

@[expose] public section

namespace Research.Generalization.ActionMemory

variable {A M R : Type*}

/-- If all omissions look identical and still require different retries,
the internal traces must separate every pair of intentions. -/
theorem retry_iff [Nonempty A] (trace : A → M) :
    (∃ retry : M → A, ∀ a, retry (trace a) = a) ↔ Function.Injective trace :=
  decoder_iff trace id

theorem retry_capacity [Fintype A] [Fintype M] (trace : A → M)
    (retry : M → A) (restores : ∀ a, retry (trace a) = a) :
    Fintype.card A ≤ Fintype.card M :=
  Fintype.card_le_of_injective trace (Function.LeftInverse.injective restores)

/-- A retained intention and the delivered impulse need not coincide.
An inverse event can cause a second collision if it overwrites the trace. -/
theorem overwrite_obstruction (read : M → R) (trace : A → M)
    (overwrite : A → M → M) (inverse : A) (a b : A) (f : A → R)
    (different : f a ≠ f b) (lost : overwrite inverse (trace a) = overwrite inverse (trace b)) :
    ¬ ∀ x, read (overwrite inverse (trace x)) = f x := by
  intro h
  exact different ((h a).symm.trans ((congrArg read lost).trans (h b)))

end Research.Generalization.ActionMemory
