import NERVA.Dynamics.Membrane
import NERVA.Learning.Homeostasis

/-! H123. Real-valued local motor regulation. Zero rest and reset, fixed
threshold one, 20 ms time constant, no additional intrinsic drives. These
are single-cell bounds independent of the number of motor cells. They do
not estimate firing probabilities, numerical error or task performance. -/
namespace Research.TerminalRegulation
open NERVA
noncomputable section

def motor : LifParams := ⟨0, 1, 0, 20000, 1000, by norm_num, by norm_num, by norm_num⟩

theorem equilibrium (i : ℝ) : lifEquilibrium motor i = i / 50 := by
  norm_num [lifEquilibrium, motor]
  ring

/-- Arbitrary time intervals, piecewise constant intrinsic currents,
no incoming synaptic impulses. Start can be above the final equilibrium. -/
def quiet (v : ℝ) (current : ℕ → ℝ) (elapsed : ℕ → ℕ) : ℕ → ℝ
  | 0 => v
  | n+1 => lifAdvance motor (current n) (quiet v current elapsed n) (elapsed n)

theorem ceiling {v bound : ℝ} (initial : v ≤ bound) (current : ℕ → ℝ)
    (elapsed : ℕ → ℕ) (n : ℕ) (cap : ∀ i < n, current i / 50 ≤ bound) :
    quiet v current elapsed n ≤ bound := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    rw [quiet]
    apply le_trans (lifAdvance_between _ _ _ _).2
    rw [equilibrium]
    exact max_le (cap n (Nat.lt_succ_self _)) (ih fun i hi => cap i (by omega))

theorem below {v : ℝ} (initial : v < 1) (current : ℕ → ℝ)
    (cap : ∀ i, current i ≤ 25) (elapsed : ℕ → ℕ) (n : ℕ) :
    quiet v current elapsed n ≤ max (1/2) v ∧ quiet v current elapsed n < 1 := by
  have bound := ceiling (le_max_right (1/2) v) current elapsed n fun i _ =>
    le_trans (by linarith [cap i] : current i / 50 ≤ 1/2) (le_max_left _ _)
  exact ⟨bound, bound.trans_lt (max_lt (by norm_num) initial)⟩

/-- Valid at any intermediate time too, by choosing the last interval
accordingly. No assumption of ongoing refractoriness is needed. -/
theorem no_spike {v : ℝ} (initial : v < 1) (current : ℕ → ℝ)
    (cap : ∀ i, current i ≤ 25) (elapsed : ℕ → ℕ) (n : ℕ)
    (s : NeuronState) (same : s.potential = quiet v current elapsed n)
    (threshold : 1 ≤ effectiveThreshold motor s) (now : SimTime) :
    ¬willFire motor s now 0 := by
  intro hit
  have le := threshold.trans (willFire_threshold hit)
  rw [same, add_zero] at le
  exact (below initial current cap elapsed n).2.not_ge le

def params (η : ℝ) : HomeostasisParams :=
  { HomeostasisParams.standard with
    targetRate := 5
    kIntrinsic := η
    minIntrinsic := -25
    maxIntrinsic := 25
    minIntrinsic_le_max := by norm_num }

/-- The two local traces are estimates. No independence is assumed. -/
def regulated (η : ℝ) (fire input : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => maintainIntrinsic (params η) (regulated η fire input n) (fire n) (input n) (1/10)

theorem clamped (η : ℝ) (fire input : ℕ → ℝ) (n : ℕ) :
    -25 ≤ regulated η fire input n ∧ regulated η fire input n ≤ 25 := by
  cases n with
  | zero => norm_num [regulated]
  | succ n =>
    exact maintainIntrinsic_mem (params η) (regulated η fire input n)
      (fire n) (input n) (1/10)

/-- Insufficient input can only lower this upper bound. -/
theorem rate_upper {η f : ℝ} (learn : 0 ≤ η) (hf : 0 ≤ f) (x : ℝ) :
    intrinsicRate (params η) f x ≤ 5*η := by
  unfold intrinsicRate
  split
  · change -η * (f - 5) ≤ 5*η
    nlinarith [mul_nonneg learn hf]
  · rename_i h
    have lack : 0 ≤ (params η).targetInput - x := sub_nonneg.mpr (lt_of_not_ge h).le
    have gate : 0 ≤ smoothGateRule (params η).transitionWidth (f - (params η).targetRate) := by
      unfold smoothGateRule
      split
      · split <;> norm_num
      · exact le_max_left _ _
    apply le_trans _ (show (0 : ℝ) ≤ 5*η by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos learn (neg_nonpos.mpr
      (add_nonneg (le_max_left _ _) (mul_nonneg lack gate)))

theorem growth {η : ℝ} (learn : 0 ≤ η) (fire input : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ fire i) (n : ℕ) :
    regulated η fire input n ≤ n * η / 2 := by
  induction n with
  | zero => simp [regulated]
  | succ n ih =>
    rw [regulated, maintainIntrinsic]
    apply max_le
    · change (-25 : ℝ) ≤ _
      exact le_trans (by norm_num : (-25 : ℝ) ≤ 0) (by positivity)
    · apply (min_le_right _ _).trans
      rw [Nat.cast_succ]
      linarith [rate_upper learn (hf n) (input n)]

theorem first_second {η : ℝ} (learn : 0 ≤ η) (fire input : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ fire i) {n : ℕ} (hn : n ≤ 10) :
    regulated η fire input n ≤ 5*η ∧
    lifEquilibrium motor (regulated η fire input n) ≤ η/10 := by
  have nle : (n : ℝ) ≤ 10 := by exact_mod_cast hn
  have upper : regulated η fire input n ≤ 5*η := by
    linarith [growth learn fire input hf n, mul_le_mul_of_nonneg_right nle learn]
  rw [equilibrium]
  exact ⟨upper, by linarith⟩

/-- Between two matched voltage trajectories, common inputs cancel.
The same reset in both arms clears the voltage difference. This does
not apply after a first unmatched spike or reset. -/
def driven (v : ℝ) (current : ℕ → ℝ) (elapsed : ℕ → ℕ)
    (pulse : ℕ → ℝ) (reset : ℕ → Bool) : ℕ → ℝ
  | 0 => v
  | n+1 => if reset n then 0 else
      lifAdvance motor (current n) (driven v current elapsed pulse reset n) (elapsed n) + pulse n

theorem shift (v : ℝ) (current : ℕ → ℝ) (elapsed : ℕ → ℕ)
    (pulse : ℕ → ℝ) (reset : ℕ → Bool) (n : ℕ) {limit : ℝ}
    (nonneg : 0 ≤ limit) (cap : ∀ i < n, current i / 50 ≤ limit) :
    driven v current elapsed pulse reset n -
      driven v (fun _ => 0) elapsed pulse reset n ≤ limit := by
  induction n with
  | zero => simpa [driven] using nonneg
  | succ n ih =>
    rw [driven, driven]
    split
    · simpa using nonneg
    · have step (x y i u) :
          lifAdvance motor i x u + pulse n - (lifAdvance motor 0 y u + pulse n) =
          lifAdvance motor i (x-y) u := by
        simp only [lifAdvance, decayTowards, equilibrium]
        ring
      rw [step]
      apply le_trans (lifAdvance_between _ _ _ _).2
      rw [equilibrium]
      exact max_le (cap n (Nat.lt_succ_self _)) (ih fun i hi => cap i (by omega))

/-- count i counts completed 100 ms updates before interval i. A maximum
of ten gives a one-sided bound on the positive shift in the first second.
This does not bound the absolute size of downward corrections. -/
theorem voltage_first_second {η : ℝ} (learn : 0 ≤ η) (fire input : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ fire i) (v : ℝ) (elapsed count : ℕ → ℕ)
    (pulse : ℕ → ℝ) (reset : ℕ → Bool) (n : ℕ) (updates : ∀ i < n, count i ≤ 10) :
    driven v (fun i => regulated η fire input (count i)) elapsed pulse reset n -
      driven v (fun _ => 0) elapsed pulse reset n ≤ η/10 := by
  apply shift v _ elapsed pulse reset n (by positivity)
  intro i hi
  simpa only [equilibrium] using (first_second learn fire input hf (updates i hi)).2

theorem examples (fire input : ℕ → ℝ) (hf : ∀ i, 0 ≤ fire i) (v : ℝ)
    (elapsed count : ℕ → ℕ) (pulse : ℕ → ℝ) (reset : ℕ → Bool)
    (n : ℕ) (updates : ∀ i < n, count i ≤ 10) :
    let delta := fun η => driven v (fun i => regulated η fire input (count i)) elapsed pulse reset n -
      driven v (fun _ => 0) elapsed pulse reset n
    delta (1/1000) ≤ 1/10000 ∧ delta (1/10) ≤ 1/100 ∧ delta 1 ≤ 1/10 := by
  intro delta
  have bound (η : ℝ) (h : 0 ≤ η) : delta η ≤ η/10 :=
    voltage_first_second h fire input hf v elapsed count pulse reset n updates
  exact ⟨(bound (1/1000) (by norm_num)).trans (by norm_num),
         (bound (1/10) (by norm_num)).trans (by norm_num), bound 1 (by norm_num)⟩

end
end Research.TerminalRegulation
