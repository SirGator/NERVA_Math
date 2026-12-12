import NERVA.Dynamics.Membrane

/-! H125. Equalizing a fixed current vector across identical motor cells.
Exact real arithmetic for a single common integration interval with one
terminal synaptic pulse per cell. Comparisons before thresholding do not
extend across different spikes, resets or refractory histories. -/
namespace Research.TerminalMeanCurrent
open NERVA
noncomputable section

abbrev Port := Fin 29
def motor : LifParams := ⟨0, 1, 0, 20000, 1000, by norm_num, by norm_num, by norm_num⟩

def mean (I : Port → ℝ) := (∑ k, I k) / 29

/-- Each cell retains its own initial potential and its own pulse.
Only the vector of constant currents is replaced. -/
theorem sum_preserved (I J v pulse : Port → ℝ) (dt : ℕ) (same : ∑ k, I k = ∑ k, J k) :
    (∑ k, (lifAdvance motor (I k) (v k) dt + pulse k)) =
    (∑ k, (lifAdvance motor (J k) (v k) dt + pulse k)) := by
  simp only [lifAdvance, decayTowards, lifEquilibrium, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, same]

theorem equalized (I v pulse : Port → ℝ) (dt : ℕ) :
    (∑ k, (lifAdvance motor (I k) (v k) dt + pulse k)) =
    (∑ k, (lifAdvance motor (mean I) (v k) dt + pulse k)) := by
  apply sum_preserved I (fun _ => mean I)
  simp [mean, Port]
  ring

/-- Two exceptional currents at ports 0 and 1. The other 27 equal the mean. -/
def localI (k : Port) : ℝ := 12 + (if k = 0 then 12 else 0) - (if k = 1 then 12 else 0)

theorem matched : mean localI = 12 ∧ ∀ k, 0 ≤ localI k ∧ localI k ≤ 24 := by
  constructor
  · norm_num [mean, localI, Port, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  · intro k
    unfold localI
    split_ifs <;> norm_num

/-- 10 ms after rest, before adding n synchronous contacts of strength
3/160 = 0.01875. The cell starts with no refractory block or adaptation. -/
def hit (i : ℝ) (n : ℕ) : Prop :=
  willFire motor { NeuronState.rest motor with potential := lifAdvance motor i 0 10000 }
    10000 (n * (3/160))

private theorem hit_iff (i : ℝ) (n : ℕ) :
    hit i n ↔ 1 ≤ i/50 * (1 - Real.exp (-(1/2))) + n * (3/160) := by
  norm_num [hit, willFire, effectiveThreshold, isRefractory, NeuronState.rest,
    lifAdvance, decayTowards, lifEquilibrium, decayFactor, motor]
  ring_nf

private theorem damping :
    1/2 < Real.exp (-(1/2)) ∧ Real.exp (-(1/2)) < 2/3 := by
  constructor
  · linarith [Real.add_one_lt_exp (x := -(1/2)) (by norm_num)]
  · rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_lt_exp (x := 1/2) (by norm_num)]

/-- Identical arrivals at the two exceptional ports. At 45 arrivals
equalization removes the only spike. At 50 it adds a second spike. -/
theorem reversal :
    hit 24 45 ∧ ¬hit 0 45 ∧ ¬hit 12 45 ∧
    hit 24 50 ∧ ¬hit 0 50 ∧ hit 12 50 := by
  obtain ⟨lo,hi⟩ := damping
  simp only [hit_iff]
  norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def arrivals (n : ℕ) (k : Port) := if k = 0 ∨ k = 1 then n else 0

/-- Full output sets at this tick. No claim about the decoder's choice
on an entire window follows from this spike comparison. -/
theorem all_ports (k : Port) :
    (hit (localI k) (arrivals 45 k) ↔ k = 0) ∧
    ¬hit (mean localI) (arrivals 45 k) ∧
    (hit (localI k) (arrivals 50 k) ↔ k = 0) ∧
    (hit (mean localI) (arrivals 50 k) ↔ k = 0 ∨ k = 1) := by
  obtain ⟨a,b,c,d,e,f⟩ := reversal
  have quiet : ¬hit 12 0 := by
    rw [hit_iff]
    norm_num
    linarith [damping.1]
  rw [matched.1]
  by_cases first : k = 0
  · subst k
    norm_num [localI, arrivals, a, c, d, f]
  by_cases second : k = 1
  · subst k
    norm_num [localI, arrivals, b, c, e, f]
  simp [localI, arrivals, first, second, quiet]

end
end Research.TerminalMeanCurrent
