import Token.Memory.SignalDelay

/-!
# Response boundaries and an unavoidable first-symbol loss

A single answer marker has the same duration as a token. Couple the
trajectories immediately before their last differing word. If both events
together take at most two ticks, no hidden path has time to influence the
first answer. This also applies to the next output immediately after a
forced change of one generated symbol with a period of at most two.

The bound uses distinct target tokens, a balanced empirical distribution and
a single common prediction. It makes no claim that three ticks suffice.
-/
namespace NERVA.Token.DirectPorts

open NERVA.Development.RelayPaths NERVA.Dynamics.SignalDelay
open IntegratedOutput
noncomputable section

variable {V N H S X : Type}

/-- At most one distinct label can win under any deterministic decoding
of one common distribution. The decoder need not be an argmax. -/
theorem one_correct [DecidableEq V] (labels : Finset V) (q : V → Activity V)
    (decode : Activity V → V) (common : Activity V)
    (same : ∀ i ∈ labels, q i = common) :
    {i ∈ labels | decode (q i) = i}.card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨il, eqi⟩ := Finset.mem_filter.mp hi
  obtain ⟨jl, eqj⟩ := Finset.mem_filter.mp hj
  rw [same i il] at eqi
  rw [same j jl] at eqj
  exact eqi.symm.trans eqj

/-- A common probability vector cannot beat the equiprobable loss
on a nonempty collection of distinct targets. Mass outside the
collection can only increase the lower bound. -/
theorem indistinguishable_loss [Fintype V] (labels : Finset V) (ne : labels.Nonempty)
    (p : Activity V) (pos : ∀ i, 0 < p i) (unit : ∑ i, p i = 1) :
    (labels.card : ℝ) * Real.log labels.card ≤ ∑ i ∈ labels, - Real.log (p i) := by
  let m := (labels.card : ℝ)
  have mp : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
  have mass : ∑ i ∈ labels, p i ≤ 1 := by
    refine le_trans ?_ unit.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (pos i).le)
  have bound (i : V) : Real.log m + 1 - m * p i ≤ -Real.log (p i) := by
    have h := Real.log_le_sub_one_of_pos (mul_pos mp (pos i))
    rw [Real.log_mul mp.ne' (pos i).ne'] at h
    linarith
  refine le_trans ?_ (Finset.sum_le_sum (s := labels) (fun i _ => bound i))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  change m * Real.log m ≤ m * (Real.log m + 1) - m * ∑ i ∈ labels, p i
  nlinarith [mul_le_mul_of_nonneg_left mass mp.le]

/-- Each label indexes the whole continuation trajectory in which that
label is requested. Compare each to the same reference trajectory. -/
theorem Wiring.early_score [Fintype V] [DecidableEq V] (w : Wiring V N) {E : Edges N}
    (hidden : ∀ a b, ¬ E (w.port (.inl a)) (w.port (.inr b)))
    {x : V → ℕ → N → X} {y : ℕ → N → X}
    {h : V → ℕ → N → H} {g : ℕ → N → H}
    {s : V → ℕ → N → N → S} {r : ℕ → N → N → S}
    (labels : Finset V) (ne : labels.Nonempty)
    (coupled : ∀ i ∈ labels, Coupled E (x i) y (h i) g (s i) r)
    (drive : ∀ i ∈ labels, ∀ d j, x i d j ≠ y d j → ∃ a : V, j = w.port (.inl a))
    {period markers : ℕ} (early : (markers + 1) * period ≤ 2)
    (activity : H → ℝ) (temperature : ℝ) (decode : Activity V → V) :
    let t := (markers + 1) * period
    let q := fun i => probability temperature (w.outputs (activity ∘ h i t))
    {i ∈ labels | decode (q i) = i}.card ≤ 1 ∧
      (labels.card : ℝ) * Real.log labels.card ≤ ∑ i ∈ labels, -Real.log (q i i) := by
  intro t q
  let score := fun j => w.outputs (activity ∘ g t) j / temperature
  let p := maskedSoftmax Finset.univ score
  have same (i) (hi : i ∈ labels) : q i = p :=
    w.early_distribution hidden (coupled i hi) (drive i hi) early activity temperature
  refine ⟨one_correct labels q decode p same, ?_⟩
  have all := ne.mono (Finset.subset_univ labels)
  have pos (i) : 0 < p i :=
    div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) all)
  refine le_trans (indistinguishable_loss labels ne p pos (sum_maskedSoftmax _ score all)) ?_
  exact Finset.sum_le_sum fun i hi => by rw [same i hi]

end
end NERVA.Token.DirectPorts
