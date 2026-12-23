module

public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace NERVA.Token

/-- Float slots requested over one backward call, counting the initial row
seed and two temporary row vectors per recorded step. Input gradients retained
in the tape result are outside this count. -/
def perStepBackwardScratch (rows steps : ℕ) : ℕ :=
  rows + steps * (2 * rows)

/-- Float slots requested with one row seed and one reusable transport vector.
The row seed also stores the direct cell derivative after it has been read. -/
def reusedBackwardScratch (rows : ℕ) : ℕ :=
  2 * rows

/-- With at least one recorded step, the eliminated allocation volume is one
row vector for the first step and two more per subsequent step. This counts
requested slots, independently of peak live memory or runtime. -/
theorem backwardScratch_savings (rows remainingSteps : ℕ) :
    reusedBackwardScratch rows + rows + remainingSteps * (2 * rows) =
      perStepBackwardScratch rows (remainingSteps + 1) := by
  simp only [reusedBackwardScratch, perStepBackwardScratch, Nat.add_mul, Nat.one_mul]
  omega

end NERVA.Token
