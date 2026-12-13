import Research.Model.PlasticMemory

/-! Four individual channels and their six unordered conjunctions.
The overlap r is the number of shared individual channels. These
are nominal gains before local protection and weight-dependent
soft landing. Neither accuracy nor actual drift is predicted. -/
namespace Research.PlasticRates

def total (single pair r : ℚ) : ℚ :=
  single * r + pair * (r * (r-1)/2)

def uniform := total (1/4) (1/4)
def fast := total (1/16) (3/8)
def slow := total (7/16) (1/8)

theorem matched : fast 4 = 5/2 ∧ uniform 4 = 5/2 ∧ slow 4 = 5/2 := by
  norm_num [fast, uniform, slow, total]

theorem shift (r : ℚ) :
    uniform r - fast r = r*(4-r)/16 ∧
    slow r - uniform r = r*(4-r)/16 := by
  unfold uniform fast slow total
  constructor <;> ring

theorem partial_overlap (r : ℚ) (pos : 0 < r) (proper : r < 4) :
    fast r < uniform r ∧ uniform r < slow r := by
  obtain ⟨left, right⟩ := shift r
  have h := mul_pos pos (sub_pos.mpr proper)
  constructor <;> linarith

theorem peak (r : ℚ) :
    uniform r - fast r ≤ 1/4 ∧ uniform 2 - fast 2 = 1/4 := by
  rw [(shift r).1, (shift 2).1]
  constructor
  · nlinarith [sq_nonneg (r-2)]
  · norm_num

/- Different magnitudes on the two classes can reverse the order.
At r = 2 a unit pair proposal and two tiny individual proposals are
an explicit counterexample to a universal drift guarantee. -/
theorem unequal_proposals :
    total (1/4 * (1/10)) (1/4) 2 < total (1/16 * (1/10)) (3/8) 2 := by
  norm_num [total]

#print axioms matched
#print axioms shift
#print axioms partial_overlap
#print axioms peak
#print axioms unequal_proposals

end Research.PlasticRates
