import Token.Scaling.ModelSize

/-!
# Feasible sizes of the direct token seed

A seed has two disjoint populations of V ports. Each port chooses d
different interior targets. Every fifth interior cell is inhibitory.
Each output needs a contact from an excitatory interior cell, and every
cell supplies exactly d contacts. The results concern initial counts,
before structural training, with positive vocabulary and degree.
-/

namespace NERVA.Token.DirectBudget

/-- Least number of interior cells providing q excitatory sources. -/
def interiorFor (q : ℕ) : ℕ := q + (q - 1) / 4

theorem interiorFor_le_iff (q core : ℕ) :
    interiorFor q ≤ core ↔ q ≤ core - core / 5 := by
  unfold interiorFor
  omega

/-- Ceil(V / d) excitatory sources are needed to supply all outputs. -/
def sources (v d : ℕ) : ℕ := (v - 1) / d + 1

theorem sources_le_iff {v d : ℕ} (hv : 0 < v) (hd : 0 < d) (e : ℕ) :
    sources v d ≤ e ↔ v ≤ e * d := by
  unfold sources
  rw [← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul hd]
  omega

def minimum (v d : ℕ) : ℕ := 2 * v + max d (interiorFor (sources v d))

/-- The two independent slot checks made by the direct seed constructor. -/
def slots (v d n : ℕ) : Prop :=
  let core := n - 2 * v
  d ≤ core ∧ v ≤ (core - core / 5) * d

theorem minimum_le_iff {v d : ℕ} (hv : 0 < v) (hd : 0 < d) (n : ℕ) :
    minimum v d ≤ n ↔ slots v d n := by
  unfold minimum slots
  dsimp only
  rw [← sources_le_iff hv hd, ← interiorFor_le_iff]
  omega

/-- With individual biases, keep only the shared memory trainable.
Otherwise both shared parameters learn. -/
def parameters (d n : ℕ) (individual : Bool) : ℕ :=
  if individual then n * d + n + 1 else n * d + 2

def perNeuron (d : ℕ) (individual : Bool) := if individual then d + 1 else d

def shared (individual : Bool) : ℕ := if individual then 1 else 2

theorem parameters_eq (d n : ℕ) (individual : Bool) :
    parameters d n individual = n * perNeuron d individual + shared individual := by
  cases individual <;> simp [parameters, perNeuron, shared, Nat.mul_add]

/-- Joint upper bound from the neuron ceiling, trainable scalars and
edge visits. The standard seed takes four ticks per token. -/
def limit (d ceiling budget visits : ℕ) (individual : Bool) : ℕ :=
  min (min ceiling ((budget - shared individual) / perNeuron d individual))
    (visits / (d * 4))

def feasible (v d ceiling budget visits : ℕ) (individual : Bool) (n : ℕ) : Prop :=
  slots v d n ∧ n ≤ ceiling ∧ parameters d n individual ≤ budget ∧ n * d * 4 ≤ visits

theorem feasible_iff {v d : ℕ} (hv : 0 < v) (hd : 0 < d)
    (ceiling budget visits : ℕ) (individual : Bool) (n : ℕ) :
    feasible v d ceiling budget visits individual n ↔
      minimum v d ≤ n ∧ n ≤ limit d ceiling budget visits individual := by
  have hp : 0 < perNeuron d individual := by cases individual <;> simp [perNeuron, hd]
  unfold feasible limit
  rw [← minimum_le_iff hv hd, parameters_eq, le_min_iff, le_min_iff,
    Nat.le_div_iff_mul_le hp, Nat.le_div_iff_mul_le (by omega : 0 < d * 4), Nat.mul_assoc n d 4]
  have hmin : 0 < minimum v d := by unfold minimum; omega
  by_cases hn : 0 < n
  · have := Nat.mul_pos hn hp
    omega
  · omega

/-- A nonempty feasible interval ends at the fitted size. Even a budget
below the shared parameter count gives an empty interval. -/
theorem limit_spec {v d : ℕ} (hv : 0 < v) (hd : 0 < d)
    (ceiling budget visits : ℕ) (individual : Bool) :
    let best := limit d ceiling budget visits individual
    let candidates := {n | feasible v d ceiling budget visits individual n}
    if minimum v d ≤ best then IsGreatest candidates best else candidates = ∅ := by
  dsimp only
  split
  next h =>
    exact ⟨(feasible_iff hv hd _ _ _ _ _).mpr ⟨h, le_rfl⟩,
      fun n hn => ((feasible_iff hv hd _ _ _ _ n).mp hn).2⟩
  next h =>
    apply Set.eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨lower, upper⟩ := (feasible_iff hv hd _ _ _ _ n).mp hn
    exact h (lower.trans upper)

example : minimum 9 2 = 24 := by decide
example : minimum 32768 4 = 75775 := by decide
example : limit 4 1000000 4000002 16000000 false = 1000000 := by decide
example : limit 4 1000000 4000002 16000000 true = 800000 := by decide

end NERVA.Token.DirectBudget
