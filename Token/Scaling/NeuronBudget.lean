import Token.Scaling.ModelSize

/-!
# Fitting the largest cyclic token model within two budgets

The sizing command first bounds the search interval using the number of
edge visits. The remaining search tests only the total parameter count.
All arithmetic below is over natural numbers. The Rust constructor checks
the representable dimensions separately.
-/

namespace NERVA.Token.Budget

/-- Upper midpoint, including the upper endpoint on a two-element interval. -/
private def middle (lo hi : ℕ) := lo + (hi - lo + 1) / 2

/-- Binary search with a feasible lower endpoint. -/
def search (cost : ℕ → ℕ) (budget lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := middle lo hi
    if cost mid ≤ budget then search cost budget mid hi
    else search cost budget lo (mid - 1)
  else lo
termination_by hi - lo
decreasing_by all_goals unfold middle; omega

/-- Search never leaves the interval, returns an affordable point and
dominates every affordable point at or below the upper bound. -/
theorem search_spec (cost : ℕ → ℕ) (budget lo hi : ℕ)
    (mono : Monotone cost) (ordered : lo ≤ hi) (fits : cost lo ≤ budget) :
    let best := search cost budget lo hi
    lo ≤ best ∧ best ≤ hi ∧ cost best ≤ budget ∧
      ∀ n ≤ hi, cost n ≤ budget → n ≤ best := by
  induction lo, hi using search.induct cost budget with
  | case1 lo hi h mid affordable ih =>
    rw [search, dite_eq_left h, ite_eq_left affordable]
    obtain ⟨hl, hh, hf, greatest⟩ := ih (by unfold mid middle; omega) affordable
    exact ⟨le_trans (by unfold mid middle; omega) hl, hh, hf, greatest⟩
  | case2 lo hi h mid expensive ih =>
    rw [search, dite_eq_left h, ite_eq_right expensive]
    obtain ⟨hl, hh, hf, greatest⟩ := ih (by unfold mid middle; omega) fits
    refine ⟨hl, le_trans hh (by unfold mid middle; omega), hf, ?_⟩
    intro n within affordable
    apply greatest n _ affordable
    have : n < mid := lt_of_not_ge fun hmn => expensive ((mono hmn).trans affordable)
    omega
  | case3 lo hi h =>
    rw [search, dite_eq_right h]
    exact ⟨le_rfl, ordered, fits, fun _ hn _ => by omega⟩

end NERVA.Token.Budget

namespace NERVA.Token.ModelSize

open Budget

/-- A candidate varies only the neuron count. -/
def fitsBudget (m : ModelSize) (parameters visits n : ℕ) : Prop :=
  let candidate := {m with neurons := n}
  max (m.layers + 2) m.degree ≤ n ∧ n ≤ m.neurons ∧
    candidate.tokenParameters ≤ parameters ∧ candidate.backboneOps ≤ visits

/-- The same interval and upper-midpoint rule as the Rust sizing command. -/
def fitNeuronBudget (m : ModelSize) (parameters visits : ℕ) : Option ℕ :=
  let lo := max (m.layers + 2) m.degree
  let hi := min m.neurons (visits / (m.degree * m.steps))
  let cost := fun n => ({m with neurons := n} : ModelSize).tokenParameters
  if lo ≤ hi ∧ cost lo ≤ parameters then some (search cost parameters lo hi)
  else none

/-- A successful search returns the greatest feasible size. Failure
certifies that the candidate set is empty. The caller checks the fixed
dimensions, in particular the strictly positive degree and step count. -/
theorem fitNeuronBudget_spec (m : ModelSize) (parameters visits : ℕ)
    (hl : 2 ≤ m.layers) (hd : 0 < m.degree) (hk : 0 < m.steps) :
    match m.fitNeuronBudget parameters visits with
    | some n => IsGreatest {k | m.fitsBudget parameters visits k} n
    | none => ∀ k, ¬ m.fitsBudget parameters visits k := by
  let lo := max (m.layers + 2) m.degree
  let hi := min m.neurons (visits / (m.degree * m.steps))
  let cost := fun n => ({m with neurons := n} : ModelSize).tokenParameters
  have mono : Monotone cost :=
    fun a b hab => tokenParameters_mono {m with neurons := a} b hl hab
  have iff_fit (n : ℕ) :
      m.fitsBudget parameters visits n ↔ lo ≤ n ∧ n ≤ hi ∧ cost n ≤ parameters := by
    simp only [fitsBudget, backboneOps_eq, hi, le_min_iff,
      Nat.le_div_iff_mul_le (Nat.mul_pos hd hk), lo, cost]
    tauto
  change (match (if lo ≤ hi ∧ cost lo ≤ parameters then
      some (search cost parameters lo hi) else none) with
    | some n => IsGreatest {k | m.fitsBudget parameters visits k} n
    | none => ∀ k, ¬ m.fitsBudget parameters visits k)
  split_ifs with h
  · obtain ⟨lower, upper, ok, greatest⟩ := search_spec cost parameters lo hi mono h.1 h.2
    refine ⟨(iff_fit _).mpr ⟨lower, upper, ok⟩, ?_⟩
    intro k hk'
    obtain ⟨_, within, affordable⟩ := (iff_fit k).mp hk'
    exact greatest k within affordable
  · intro k hk'
    obtain ⟨lower, upper, affordable⟩ := (iff_fit k).mp hk'
    exact h ⟨lower.trans upper, (mono lower).trans affordable⟩

example : fitNeuronBudget ⟨384, 4, 8, 4, 512, 27⟩ 4500 12288 = some 206 := by
  decide +kernel

example : fitNeuronBudget ⟨10, 2, 2, 4, 16, 3⟩ 25 32 = some 4 := by decide +kernel
example : fitNeuronBudget ⟨10, 2, 2, 4, 16, 3⟩ 24 32 = none := by decide +kernel
example : fitNeuronBudget ⟨10, 2, 2, 4, 16, 3⟩ 25 31 = none := by decide +kernel

end NERVA.Token.ModelSize
